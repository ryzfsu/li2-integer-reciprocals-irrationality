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
def q11EdgeS000G007082P00U : Rat := ((10781933784603437132919 : Rat) / 5000165455763525405000)
def q11EdgeS000G007082P00LogArgument : Rat := ((116254434468420514958045565644377502873460561 : Rat) / 25001654585010863733774739594080414025000000)
def q11EdgeS000G007082P00AtanArgument : Rat := ((3593977928201145710973 : Rat) / 21955340650000000000)
theorem q11EdgeS000G007082P00U_exact : q11EdgeS000G007082X - pinnedEdge 0 = q11EdgeS000G007082P00U := by
  have hBridge1 : q11EdgeS000G007082X = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031975148544318484169 : Int) * 32 - (8 : Int) * 5000165455763525405000) * (5000165455763525405000 : Int) = (10781933784603437132919 : Int) * 5000165455763525405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G007082X - pinnedEdge 0) = N3.frac (10781933784603437132919) (5000165455763525405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G007082P00U = N3.frac (10781933784603437132919) (5000165455763525405000) := rfl
  have hInt9 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10781933784603437132919 : Int) * 5000165455763525405000 = (10781933784603437132919 : Int) * 5000165455763525405000 := rfl
  have hBridge12 : (q11EdgeS000G007082X - pinnedEdge 0) = q11EdgeS000G007082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G007082P00LogArgument_exact : q11EdgeS000G007082P00U ^ 2 + q11EdgeS000G007082Y ^ 2 = q11EdgeS000G007082P00LogArgument := by
  have hBridge1 : q11EdgeS000G007082P00U = N3.frac (10781933784603437132919) (5000165455763525405000) := rfl
  have hInt2 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10781933784603437132919 : Int) * (10781933784603437132919 : Int) * (25001654585010863733774739594080414025000000 : Int) = (116250096135572997076243065644377502873460561 : Int) * 5000165455763525405000 * 5000165455763525405000 := rfl
  have hBridge6 : (q11EdgeS000G007082P00U * q11EdgeS000G007082P00U) = N3.frac (116250096135572997076243065644377502873460561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P00U ^ 2) = (q11EdgeS000G007082P00U * q11EdgeS000G007082P00U) := pow_two q11EdgeS000G007082P00U
  have hBridge8 : (q11EdgeS000G007082P00U ^ 2) = N3.frac (116250096135572997076243065644377502873460561) (25001654585010863733774739594080414025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116250096135572997076243065644377502873460561 : Int) * 1000066183400434549350989583763216561 + (173533313900715272100000000000000 : Int) * 25001654585010863733774739594080414025000000) * (25001654585010863733774739594080414025000000 : Int) = (116254434468420514958045565644377502873460561 : Int) * 25001654585010863733774739594080414025000000 * 1000066183400434549350989583763216561 := rfl
  have hBridge21 : ((q11EdgeS000G007082P00U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = N3.frac (116254434468420514958045565644377502873460561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G007082P00LogArgument = N3.frac (116254434468420514958045565644377502873460561) (25001654585010863733774739594080414025000000) := rfl
  have hInt23 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116254434468420514958045565644377502873460561 : Int) * 25001654585010863733774739594080414025000000 = (116254434468420514958045565644377502873460561 : Int) * 25001654585010863733774739594080414025000000 := rfl
  have hBridge26 : ((q11EdgeS000G007082P00U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = q11EdgeS000G007082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G007082P00AtanArgument_exact : q11EdgeS000G007082P00U / q11EdgeS000G007082Y = q11EdgeS000G007082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G007082P00U = N3.frac (10781933784603437132919) (5000165455763525405000) := rfl
  have hBridge2 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13173204390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10781933784603437132919 : Int) * 1000033091152705081 * (21955340650000000000 : Int) = (3593977928201145710973 : Int) * 5000165455763525405000 * (13173204390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G007082P00U / q11EdgeS000G007082Y) = N3.frac (3593977928201145710973) (21955340650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G007082P00AtanArgument = N3.frac (3593977928201145710973) (21955340650000000000) := rfl
  have hInt10 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3593977928201145710973 : Int) * 21955340650000000000 = (3593977928201145710973 : Int) * 21955340650000000000 := rfl
  have hBridge13 : (q11EdgeS000G007082P00U / q11EdgeS000G007082Y) = q11EdgeS000G007082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G007082P00LogK : Int := 2
def q11EdgeS000G007082P00LogDown : Rat := ((319536608177 : Rat) / 274877906944)
def q11EdgeS000G007082P00LogUp : Rat := ((1278146432709 : Rat) / 1099511627776)
def q11EdgeS000G007082P00LogY : Rat := ((44658701233 : Rat) / 594414515121)
theorem q11EdgeS000G007082P00LogK_exact : logRed q11EdgeS000G007082P00LogArgument = q11EdgeS000G007082P00LogK := by
  have hBridge1 : q11EdgeS000G007082P00LogArgument = N3.frac (116254434468420514958045565644377502873460561) (25001654585010863733774739594080414025000000) := rfl
  have hInt2 : (25001654585010863733774739594080414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4708366117070579837314978920637128161797041 : Int) * 116254434468420514958045565644377502873460561 + (-21893288636123897371606017409364331756355688 : Int) * 25001654585010863733774739594080414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G007082P00LogArgument.num = (116254434468420514958045565644377502873460561 : Int) ∧ q11EdgeS000G007082P00LogArgument.den = (25001654585010863733774739594080414025000000 : Nat) := N3.canonical hInt2 (4708366117070579837314978920637128161797041) (-21893288636123897371606017409364331756355688) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116254434468420514958045565644377502873460561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116254434468420514958045565644377502873460561 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116254434468420514958045565644377502873460561 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001654585010863733774739594080414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001654585010863733774739594080414025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001654585010863733774739594080414025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100006618340043454935098958376321656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116254434468420514958045565644377502873460561 : Int) * 1 * (100006618340043454935098958376321656100000000 : Int) = (116254434468420514958045565644377502873460561 : Int) * 25001654585010863733774739594080414025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G007082P00LogArgument / pow2z (2 : Int)) = N3.frac (116254434468420514958045565644377502873460561) (100006618340043454935098958376321656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100006618340043454935098958376321656100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100006618340043454935098958376321656099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116254434468420514958045565644377502873460561 : Int) * 3 ≤ (4 : Int) * 100006618340043454935098958376321656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51263169954912274866259136572154115779618317 rfl
  have hBridge42 : (q11EdgeS000G007082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100006618340043454935098958376321656100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100006618340043454935098958376321656099999999 rfl
  have hInt45 : (2 : Int) * 100006618340043454935098958376321656100000000 ≤ (116254434468420514958045565644377502873460561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148750066725174635003938780180489196420381683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G007082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G007082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G007082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116254434468420514958045565644377502873460561 : Int) - (Nat.log2 25001654585010863733774739594080414025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G007082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G007082P00LogDown_exact : rdn (q11EdgeS000G007082P00LogArgument / pow2z q11EdgeS000G007082P00LogK) = q11EdgeS000G007082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G007082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P00LogArgument = N3.frac (116254434468420514958045565644377502873460561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100006618340043454935098958376321656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116254434468420514958045565644377502873460561 : Int) * 1 * (100006618340043454935098958376321656100000000 : Int) = (116254434468420514958045565644377502873460561 : Int) * 25001654585010863733774739594080414025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P00LogArgument / pow2z q11EdgeS000G007082P00LogK) = N3.frac (116254434468420514958045565644377502873460561) (100006618340043454935098958376321656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100006618340043454935098958376321656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278146432708 : Int) * 100006618340043454935098958376321656100000000 ≤ (116254434468420514958045565644377502873460561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34371234192544919566069967650971056448142336 rfl
  have hInt18 : (116254434468420514958045565644377502873460561 : Int) * 1099511627776 < ((1278146432708 : Int)+1) * 100006618340043454935098958376321656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65635384147498535369028990725350599651857663 rfl
  have hBridge19 : (rdn (q11EdgeS000G007082P00LogArgument / pow2z q11EdgeS000G007082P00LogK)) = N3.frac (1278146432708) 1099511627776 := root129_rdn_cert (1278146432708 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P00LogDown = N3.frac (319536608177) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278146432708 : Int) * 274877906944 = (319536608177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G007082P00LogArgument / pow2z q11EdgeS000G007082P00LogK)) = q11EdgeS000G007082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P00LogUp_exact : rup (q11EdgeS000G007082P00LogArgument / pow2z q11EdgeS000G007082P00LogK) = q11EdgeS000G007082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G007082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P00LogArgument = N3.frac (116254434468420514958045565644377502873460561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100006618340043454935098958376321656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116254434468420514958045565644377502873460561 : Int) * 1 * (100006618340043454935098958376321656100000000 : Int) = (116254434468420514958045565644377502873460561 : Int) * 25001654585010863733774739594080414025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P00LogArgument / pow2z q11EdgeS000G007082P00LogK) = N3.frac (116254434468420514958045565644377502873460561) (100006618340043454935098958376321656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100006618340043454935098958376321656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278146432709 : Int)-1) * 100006618340043454935098958376321656100000000 < (116254434468420514958045565644377502873460561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34371234192544919566069967650971056448142335 rfl
  have hInt18 : (116254434468420514958045565644377502873460561 : Int) * 1099511627776 ≤ (1278146432709 : Int) * 100006618340043454935098958376321656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65635384147498535369028990725350599651857664 rfl
  have hBridge19 : (rup (q11EdgeS000G007082P00LogArgument / pow2z q11EdgeS000G007082P00LogK)) = N3.frac (1278146432709) 1099511627776 := root129_rup_cert (1278146432709 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P00LogUp = N3.frac (1278146432709) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278146432709 : Int) * 1099511627776 = (1278146432709 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G007082P00LogArgument / pow2z q11EdgeS000G007082P00LogK)) = q11EdgeS000G007082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P00LogY_exact : logCoordinate q11EdgeS000G007082P00LogDown = q11EdgeS000G007082P00LogY := by
  have hBridge1 : q11EdgeS000G007082P00LogDown = N3.frac (319536608177) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((319536608177 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (44658701233 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G007082P00LogDown - (1 : Rat)) = N3.frac (44658701233) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((319536608177 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (594414515121 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G007082P00LogDown + (1 : Rat)) = N3.frac (594414515121) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44658701233 : Int) * 274877906944 * (594414515121 : Int) = (44658701233 : Int) * 274877906944 * (594414515121 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G007082P00LogDown - (1 : Rat)) / (q11EdgeS000G007082P00LogDown + (1 : Rat))) = N3.frac (44658701233) (594414515121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G007082P00LogDown = ((q11EdgeS000G007082P00LogDown - (1 : Rat)) / (q11EdgeS000G007082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G007082P00LogDown = N3.frac (44658701233) (594414515121) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G007082P00LogY = N3.frac (44658701233) (594414515121) := rfl
  have hInt23 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44658701233 : Int) * 594414515121 = (44658701233 : Int) * 594414515121 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G007082P00LogDown = q11EdgeS000G007082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G007082P00LogH0 : Rat := ((101147380593993329783641419727524245045529179158231979864865450321186407722625805158673752684532078507343964314388848732 : Rat) / 100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685)
def q11EdgeS000G007082P00LogH1 : Rat := ((95567391262571718255198510815788317954183381435073637426194343959012005440238936954576423710623 : Rat) / 285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285)
def q11EdgeS000G007082P00LogH2 : Rat := ((162391409699385939760124443480217602187077911557363633320041387687331552 : Rat) / 808682175560711428380873728849393515212369586597902710975401614581889885)
def q11EdgeS000G007082P00LogH3 : Rat := ((65681379861581893203171891306234356907501785435 : Rat) / 457750739356635400986558377228820970575318735897)
def q11EdgeS000G007082P00LogH4 : Rat := ((144613495185712374650876 : Rat) / 1295538257883956304697017)
def q11EdgeS000G007082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P00LogP1 : Rat := ((1994399595818355720289 : Rat) / 353328615786533537644641)
def q11EdgeS000G007082P00LogP2 : Rat := ((3977629747800420659890335850839728006243521 : Rat) / 124841110733627836632697739244223901065996018881)
def q11EdgeS000G007082P00LogP3 : Rat := ((7932983161328227162219085227870486432526301031820257517094497569 : Rat) / 44109936848766077911684021573603282647947431996249238780476451704466721)
def q11EdgeS000G007082P00LogP4 : Rat := ((15821538410586838063427012509020594792760081226805266783721082277525418843557554477441 : Rat) / 15585302929205927442459098805851188763189193827171441940642398741913431485530424070141308492161)
def q11EdgeS000G007082P00LogP5 : Rat := ((31554469811298980008105290146629422790938776892471906172048649960389245610695501743224722938008586556500449 : Rat) / 5506733510590136841206289553488511655834088544789603144994856990663250635379035258572916535084982048162491351152159201)
def q11EdgeS000G007082P00LogP6 : Rat := ((62932221837917193022841370081059227205428322017780343644751343678420775185411008755559230432880458400333417249629882136546909761 : Rat) / 1945686528802131471714646701251390914370748640897175936253769158694957555064516631428053966266617897244995378068537650411970003647702996491841)
theorem q11EdgeS000G007082P00LogH6_exact : hsum (q11EdgeS000G007082P00LogY ^ 2) 6 0 = q11EdgeS000G007082P00LogH6 := by
  have hBridge1 : q11EdgeS000G007082P00LogY = N3.frac (44658701233) (594414515121) := rfl
  have hInt2 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44658701233 : Int) * (44658701233 : Int) * (353328615786533537644641 : Int) = (1994399595818355720289 : Int) * 594414515121 * 594414515121 := rfl
  have hBridge6 : (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) = N3.frac (1994399595818355720289) (353328615786533537644641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P00LogY ^ 2) = (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) := pow_two q11EdgeS000G007082P00LogY
  have hBridge8 : (q11EdgeS000G007082P00LogY ^ 2) = N3.frac (1994399595818355720289) (353328615786533537644641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G007082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G007082P00LogH5_exact : hsum (q11EdgeS000G007082P00LogY ^ 2) 5 1 = q11EdgeS000G007082P00LogH5 := by
  have hBridge1 : q11EdgeS000G007082P00LogY = N3.frac (44658701233) (594414515121) := rfl
  have hInt2 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44658701233 : Int) * (44658701233 : Int) * (353328615786533537644641 : Int) = (1994399595818355720289 : Int) * 594414515121 * 594414515121 := rfl
  have hBridge6 : (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) = N3.frac (1994399595818355720289) (353328615786533537644641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P00LogY ^ 2) = (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) := pow_two q11EdgeS000G007082P00LogY
  have hBridge8 : (q11EdgeS000G007082P00LogY ^ 2) = N3.frac (1994399595818355720289) (353328615786533537644641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1994399595818355720289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 353328615786533537644641 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH6)) = q11EdgeS000G007082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P00LogY ^ 2) 5 0 q11EdgeS000G007082P00LogH6 q11EdgeS000G007082P00LogH5 q11EdgeS000G007082P00LogH6_exact hBridge32
theorem q11EdgeS000G007082P00LogH4_exact : hsum (q11EdgeS000G007082P00LogY ^ 2) 4 2 = q11EdgeS000G007082P00LogH4 := by
  have hBridge1 : q11EdgeS000G007082P00LogY = N3.frac (44658701233) (594414515121) := rfl
  have hInt2 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44658701233 : Int) * (44658701233 : Int) * (353328615786533537644641 : Int) = (1994399595818355720289 : Int) * 594414515121 * 594414515121 := rfl
  have hBridge6 : (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) = N3.frac (1994399595818355720289) (353328615786533537644641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P00LogY ^ 2) = (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) := pow_two q11EdgeS000G007082P00LogY
  have hBridge8 : (q11EdgeS000G007082P00LogY ^ 2) = N3.frac (1994399595818355720289) (353328615786533537644641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P00LogH4 = N3.frac (144613495185712374650876) (1295538257883956304697017) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3886614773651868914091051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1994399595818355720289 : Int) * (1 : Int) * (3886614773651868914091051 : Int) = (1994399595818355720289 : Int) * 353328615786533537644641 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH5) = N3.frac (1994399595818355720289) (3886614773651868914091051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3886614773651868914091051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1295538257883956304697017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3886614773651868914091051 + (1994399595818355720289 : Int) * 9) * (1295538257883956304697017 : Int) = (144613495185712374650876 : Int) * 9 * 3886614773651868914091051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH5)) = N3.frac (144613495185712374650876) (1295538257883956304697017) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1295538257883956304697017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1295538257883956304697017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144613495185712374650876 : Int) * 1295538257883956304697017 = (144613495185712374650876 : Int) * 1295538257883956304697017 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH5)) = q11EdgeS000G007082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P00LogY ^ 2) 4 1 q11EdgeS000G007082P00LogH5 q11EdgeS000G007082P00LogH4 q11EdgeS000G007082P00LogH5_exact hBridge32
theorem q11EdgeS000G007082P00LogH3_exact : hsum (q11EdgeS000G007082P00LogY ^ 2) 3 3 = q11EdgeS000G007082P00LogH3 := by
  have hBridge1 : q11EdgeS000G007082P00LogY = N3.frac (44658701233) (594414515121) := rfl
  have hInt2 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44658701233 : Int) * (44658701233 : Int) * (353328615786533537644641 : Int) = (1994399595818355720289 : Int) * 594414515121 * 594414515121 := rfl
  have hBridge6 : (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) = N3.frac (1994399595818355720289) (353328615786533537644641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P00LogY ^ 2) = (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) := pow_two q11EdgeS000G007082P00LogY
  have hBridge8 : (q11EdgeS000G007082P00LogY ^ 2) = N3.frac (1994399595818355720289) (353328615786533537644641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P00LogH3 = N3.frac (65681379861581893203171891306234356907501785435) (457750739356635400986558377228820970575318735897) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P00LogH4 = N3.frac (144613495185712374650876) (1295538257883956304697017) := rfl
  have hInt19 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1295538257883956304697017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (457750739356635400986558377228820970575318735897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1994399595818355720289 : Int) * (144613495185712374650876 : Int) * (457750739356635400986558377228820970575318735897 : Int) = (288417096348264490806408844974218253884823164 : Int) * 353328615786533537644641 * 1295538257883956304697017 := rfl
  have hBridge23 : ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH4) = N3.frac (288417096348264490806408844974218253884823164) (457750739356635400986558377228820970575318735897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (457750739356635400986558377228820970575318735897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (457750739356635400986558377228820970575318735897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 457750739356635400986558377228820970575318735897 + (288417096348264490806408844974218253884823164 : Int) * 7) * (457750739356635400986558377228820970575318735897 : Int) = (65681379861581893203171891306234356907501785435 : Int) * 7 * 457750739356635400986558377228820970575318735897 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH4)) = N3.frac (65681379861581893203171891306234356907501785435) (457750739356635400986558377228820970575318735897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (457750739356635400986558377228820970575318735897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (457750739356635400986558377228820970575318735897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65681379861581893203171891306234356907501785435 : Int) * 457750739356635400986558377228820970575318735897 = (65681379861581893203171891306234356907501785435 : Int) * 457750739356635400986558377228820970575318735897 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH4)) = q11EdgeS000G007082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P00LogY ^ 2) 3 2 q11EdgeS000G007082P00LogH4 q11EdgeS000G007082P00LogH3 q11EdgeS000G007082P00LogH4_exact hBridge32
theorem q11EdgeS000G007082P00LogH2_exact : hsum (q11EdgeS000G007082P00LogY ^ 2) 2 4 = q11EdgeS000G007082P00LogH2 := by
  have hBridge1 : q11EdgeS000G007082P00LogY = N3.frac (44658701233) (594414515121) := rfl
  have hInt2 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44658701233 : Int) * (44658701233 : Int) * (353328615786533537644641 : Int) = (1994399595818355720289 : Int) * 594414515121 * 594414515121 := rfl
  have hBridge6 : (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) = N3.frac (1994399595818355720289) (353328615786533537644641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P00LogY ^ 2) = (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) := pow_two q11EdgeS000G007082P00LogY
  have hBridge8 : (q11EdgeS000G007082P00LogY ^ 2) = N3.frac (1994399595818355720289) (353328615786533537644641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P00LogH2 = N3.frac (162391409699385939760124443480217602187077911557363633320041387687331552) (808682175560711428380873728849393515212369586597902710975401614581889885) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P00LogH3 = N3.frac (65681379861581893203171891306234356907501785435) (457750739356635400986558377228820970575318735897) := rfl
  have hInt19 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (457750739356635400986558377228820970575318735897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161736435112142285676174745769878703042473917319580542195080322916377977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1994399595818355720289 : Int) * (65681379861581893203171891306234356907501785435 : Int) * (161736435112142285676174745769878703042473917319580542195080322916377977 : Int) = (130994917448730816789939542067779828920798847556618224992212954190715 : Int) * 353328615786533537644641 * 457750739356635400986558377228820970575318735897 := rfl
  have hBridge23 : ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH3) = N3.frac (130994917448730816789939542067779828920798847556618224992212954190715) (161736435112142285676174745769878703042473917319580542195080322916377977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161736435112142285676174745769878703042473917319580542195080322916377977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (808682175560711428380873728849393515212369586597902710975401614581889885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161736435112142285676174745769878703042473917319580542195080322916377977 + (130994917448730816789939542067779828920798847556618224992212954190715 : Int) * 5) * (808682175560711428380873728849393515212369586597902710975401614581889885 : Int) = (162391409699385939760124443480217602187077911557363633320041387687331552 : Int) * 5 * 161736435112142285676174745769878703042473917319580542195080322916377977 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH3)) = N3.frac (162391409699385939760124443480217602187077911557363633320041387687331552) (808682175560711428380873728849393515212369586597902710975401614581889885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (808682175560711428380873728849393515212369586597902710975401614581889885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (808682175560711428380873728849393515212369586597902710975401614581889885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (162391409699385939760124443480217602187077911557363633320041387687331552 : Int) * 808682175560711428380873728849393515212369586597902710975401614581889885 = (162391409699385939760124443480217602187077911557363633320041387687331552 : Int) * 808682175560711428380873728849393515212369586597902710975401614581889885 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH3)) = q11EdgeS000G007082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P00LogY ^ 2) 2 3 q11EdgeS000G007082P00LogH3 q11EdgeS000G007082P00LogH2 q11EdgeS000G007082P00LogH3_exact hBridge32
theorem q11EdgeS000G007082P00LogH1_exact : hsum (q11EdgeS000G007082P00LogY ^ 2) 1 5 = q11EdgeS000G007082P00LogH1 := by
  have hBridge1 : q11EdgeS000G007082P00LogY = N3.frac (44658701233) (594414515121) := rfl
  have hInt2 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44658701233 : Int) * (44658701233 : Int) * (353328615786533537644641 : Int) = (1994399595818355720289 : Int) * 594414515121 * 594414515121 := rfl
  have hBridge6 : (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) = N3.frac (1994399595818355720289) (353328615786533537644641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P00LogY ^ 2) = (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) := pow_two q11EdgeS000G007082P00LogY
  have hBridge8 : (q11EdgeS000G007082P00LogY ^ 2) = N3.frac (1994399595818355720289) (353328615786533537644641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P00LogH1 = N3.frac (95567391262571718255198510815788317954183381435073637426194343959012005440238936954576423710623) (285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P00LogH2 = N3.frac (162391409699385939760124443480217602187077911557363633320041387687331552) (808682175560711428380873728849393515212369586597902710975401614581889885) := rfl
  have hInt19 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (808682175560711428380873728849393515212369586597902710975401614581889885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1994399595818355720289 : Int) * (162391409699385939760124443480217602187077911557363633320041387687331552 : Int) * (285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285 : Int) = (323873361868828329059573668919942179138308046803714455601907202874368584219678748157316258528 : Int) * 353328615786533537644641 * 808682175560711428380873728849393515212369586597902710975401614581889885 := rfl
  have hBridge23 : ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH2) = N3.frac (323873361868828329059573668919942179138308046803714455601907202874368584219678748157316258528) (285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285 + (323873361868828329059573668919942179138308046803714455601907202874368584219678748157316258528 : Int) * 3) * (285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285 : Int) = (95567391262571718255198510815788317954183381435073637426194343959012005440238936954576423710623 : Int) * 3 * 285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH2)) = N3.frac (95567391262571718255198510815788317954183381435073637426194343959012005440238936954576423710623) (285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95567391262571718255198510815788317954183381435073637426194343959012005440238936954576423710623 : Int) * 285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285 = (95567391262571718255198510815788317954183381435073637426194343959012005440238936954576423710623 : Int) * 285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH2)) = q11EdgeS000G007082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P00LogY ^ 2) 1 4 q11EdgeS000G007082P00LogH2 q11EdgeS000G007082P00LogH1 q11EdgeS000G007082P00LogH2_exact hBridge32
theorem q11EdgeS000G007082P00LogH0_exact : hsum (q11EdgeS000G007082P00LogY ^ 2) 0 6 = q11EdgeS000G007082P00LogH0 := by
  have hBridge1 : q11EdgeS000G007082P00LogY = N3.frac (44658701233) (594414515121) := rfl
  have hInt2 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44658701233 : Int) * (44658701233 : Int) * (353328615786533537644641 : Int) = (1994399595818355720289 : Int) * 594414515121 * 594414515121 := rfl
  have hBridge6 : (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) = N3.frac (1994399595818355720289) (353328615786533537644641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P00LogY ^ 2) = (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) := pow_two q11EdgeS000G007082P00LogY
  have hBridge8 : (q11EdgeS000G007082P00LogY ^ 2) = N3.frac (1994399595818355720289) (353328615786533537644641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P00LogH0 = N3.frac (101147380593993329783641419727524245045529179158231979864865450321186407722625805158673752684532078507343964314388848732) (100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P00LogH1 = N3.frac (95567391262571718255198510815788317954183381435073637426194343959012005440238936954576423710623) (285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285) := rfl
  have hInt19 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1994399595818355720289 : Int) * (95567391262571718255198510815788317954183381435073637426194343959012005440238936954576423710623 : Int) * (100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685 : Int) = (190599566507487694859444580234864688570889170422588873293072159026812740676825418170282874640740957698289543265930047 : Int) * 353328615786533537644641 * 285730553702108669778416811440605127325135220164809768911777310268412910568057774619257322356285 := rfl
  have hBridge23 : ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH1) = N3.frac (190599566507487694859444580234864688570889170422588873293072159026812740676825418170282874640740957698289543265930047) (100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685 + (190599566507487694859444580234864688570889170422588873293072159026812740676825418170282874640740957698289543265930047 : Int) * 1) * (100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685 : Int) = (101147380593993329783641419727524245045529179158231979864865450321186407722625805158673752684532078507343964314388848732 : Int) * 1 * 100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH1)) = N3.frac (101147380593993329783641419727524245045529179158231979864865450321186407722625805158673752684532078507343964314388848732) (100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101147380593993329783641419727524245045529179158231979864865450321186407722625805158673752684532078507343964314388848732 : Int) * 100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685 = (101147380593993329783641419727524245045529179158231979864865450321186407722625805158673752684532078507343964314388848732 : Int) * 100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P00LogY ^ 2) * q11EdgeS000G007082P00LogH1)) = q11EdgeS000G007082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P00LogY ^ 2) 0 5 q11EdgeS000G007082P00LogH1 q11EdgeS000G007082P00LogH0 q11EdgeS000G007082P00LogH1_exact hBridge32
theorem q11EdgeS000G007082P00LogP0_exact : (q11EdgeS000G007082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P00LogP0 := by
  have hBridge1 : q11EdgeS000G007082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G007082P00LogP1_exact : (q11EdgeS000G007082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P00LogP1 := by
  have hBridge1 : q11EdgeS000G007082P00LogP1 = N3.frac (1994399595818355720289) (353328615786533537644641) := rfl
  have hBridge2 : q11EdgeS000G007082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P00LogY = N3.frac (44658701233) (594414515121) := rfl
  have hInt4 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44658701233 : Int) * (44658701233 : Int) * (353328615786533537644641 : Int) = (1994399595818355720289 : Int) * 594414515121 * 594414515121 := rfl
  have hBridge8 : (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) = N3.frac (1994399595818355720289) (353328615786533537644641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P00LogY ^ 2) = (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) := pow_two q11EdgeS000G007082P00LogY
  have hBridge10 : (q11EdgeS000G007082P00LogY ^ 2) = N3.frac (1994399595818355720289) (353328615786533537644641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1994399595818355720289 : Int) * (353328615786533537644641 : Int) = (1994399595818355720289 : Int) * 1 * 353328615786533537644641 := rfl
  have hBridge15 : (q11EdgeS000G007082P00LogP0 * (q11EdgeS000G007082P00LogY ^ 2)) = N3.frac (1994399595818355720289) (353328615786533537644641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1994399595818355720289 : Int) * 353328615786533537644641 = (1994399595818355720289 : Int) * 353328615786533537644641 := rfl
  have hBridge19 : (q11EdgeS000G007082P00LogP0 * (q11EdgeS000G007082P00LogY ^ 2)) = q11EdgeS000G007082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P00LogY ^ 2) 0 q11EdgeS000G007082P00LogP0 q11EdgeS000G007082P00LogP1 q11EdgeS000G007082P00LogP0_exact hBridge19
theorem q11EdgeS000G007082P00LogP2_exact : (q11EdgeS000G007082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P00LogP2 := by
  have hBridge1 : q11EdgeS000G007082P00LogP2 = N3.frac (3977629747800420659890335850839728006243521) (124841110733627836632697739244223901065996018881) := rfl
  have hBridge2 : q11EdgeS000G007082P00LogP1 = N3.frac (1994399595818355720289) (353328615786533537644641) := rfl
  have hBridge3 : q11EdgeS000G007082P00LogY = N3.frac (44658701233) (594414515121) := rfl
  have hInt4 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44658701233 : Int) * (44658701233 : Int) * (353328615786533537644641 : Int) = (1994399595818355720289 : Int) * 594414515121 * 594414515121 := rfl
  have hBridge8 : (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) = N3.frac (1994399595818355720289) (353328615786533537644641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P00LogY ^ 2) = (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) := pow_two q11EdgeS000G007082P00LogY
  have hBridge10 : (q11EdgeS000G007082P00LogY ^ 2) = N3.frac (1994399595818355720289) (353328615786533537644641) := hBridge9.trans hBridge8
  have hInt11 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124841110733627836632697739244223901065996018881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1994399595818355720289 : Int) * (1994399595818355720289 : Int) * (124841110733627836632697739244223901065996018881 : Int) = (3977629747800420659890335850839728006243521 : Int) * 353328615786533537644641 * 353328615786533537644641 := rfl
  have hBridge15 : (q11EdgeS000G007082P00LogP1 * (q11EdgeS000G007082P00LogY ^ 2)) = N3.frac (3977629747800420659890335850839728006243521) (124841110733627836632697739244223901065996018881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124841110733627836632697739244223901065996018881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124841110733627836632697739244223901065996018881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3977629747800420659890335850839728006243521 : Int) * 124841110733627836632697739244223901065996018881 = (3977629747800420659890335850839728006243521 : Int) * 124841110733627836632697739244223901065996018881 := rfl
  have hBridge19 : (q11EdgeS000G007082P00LogP1 * (q11EdgeS000G007082P00LogY ^ 2)) = q11EdgeS000G007082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P00LogY ^ 2) 1 q11EdgeS000G007082P00LogP1 q11EdgeS000G007082P00LogP2 q11EdgeS000G007082P00LogP1_exact hBridge19
theorem q11EdgeS000G007082P00LogP3_exact : (q11EdgeS000G007082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P00LogP3 := by
  have hBridge1 : q11EdgeS000G007082P00LogP3 = N3.frac (7932983161328227162219085227870486432526301031820257517094497569) (44109936848766077911684021573603282647947431996249238780476451704466721) := rfl
  have hBridge2 : q11EdgeS000G007082P00LogP2 = N3.frac (3977629747800420659890335850839728006243521) (124841110733627836632697739244223901065996018881) := rfl
  have hBridge3 : q11EdgeS000G007082P00LogY = N3.frac (44658701233) (594414515121) := rfl
  have hInt4 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44658701233 : Int) * (44658701233 : Int) * (353328615786533537644641 : Int) = (1994399595818355720289 : Int) * 594414515121 * 594414515121 := rfl
  have hBridge8 : (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) = N3.frac (1994399595818355720289) (353328615786533537644641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P00LogY ^ 2) = (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) := pow_two q11EdgeS000G007082P00LogY
  have hBridge10 : (q11EdgeS000G007082P00LogY ^ 2) = N3.frac (1994399595818355720289) (353328615786533537644641) := hBridge9.trans hBridge8
  have hInt11 : (124841110733627836632697739244223901065996018881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44109936848766077911684021573603282647947431996249238780476451704466721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3977629747800420659890335850839728006243521 : Int) * (1994399595818355720289 : Int) * (44109936848766077911684021573603282647947431996249238780476451704466721 : Int) = (7932983161328227162219085227870486432526301031820257517094497569 : Int) * 124841110733627836632697739244223901065996018881 * 353328615786533537644641 := rfl
  have hBridge15 : (q11EdgeS000G007082P00LogP2 * (q11EdgeS000G007082P00LogY ^ 2)) = N3.frac (7932983161328227162219085227870486432526301031820257517094497569) (44109936848766077911684021573603282647947431996249238780476451704466721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44109936848766077911684021573603282647947431996249238780476451704466721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44109936848766077911684021573603282647947431996249238780476451704466721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7932983161328227162219085227870486432526301031820257517094497569 : Int) * 44109936848766077911684021573603282647947431996249238780476451704466721 = (7932983161328227162219085227870486432526301031820257517094497569 : Int) * 44109936848766077911684021573603282647947431996249238780476451704466721 := rfl
  have hBridge19 : (q11EdgeS000G007082P00LogP2 * (q11EdgeS000G007082P00LogY ^ 2)) = q11EdgeS000G007082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P00LogY ^ 2) 2 q11EdgeS000G007082P00LogP2 q11EdgeS000G007082P00LogP3 q11EdgeS000G007082P00LogP2_exact hBridge19
theorem q11EdgeS000G007082P00LogP4_exact : (q11EdgeS000G007082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P00LogP4 := by
  have hBridge1 : q11EdgeS000G007082P00LogP4 = N3.frac (15821538410586838063427012509020594792760081226805266783721082277525418843557554477441) (15585302929205927442459098805851188763189193827171441940642398741913431485530424070141308492161) := rfl
  have hBridge2 : q11EdgeS000G007082P00LogP3 = N3.frac (7932983161328227162219085227870486432526301031820257517094497569) (44109936848766077911684021573603282647947431996249238780476451704466721) := rfl
  have hBridge3 : q11EdgeS000G007082P00LogY = N3.frac (44658701233) (594414515121) := rfl
  have hInt4 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44658701233 : Int) * (44658701233 : Int) * (353328615786533537644641 : Int) = (1994399595818355720289 : Int) * 594414515121 * 594414515121 := rfl
  have hBridge8 : (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) = N3.frac (1994399595818355720289) (353328615786533537644641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P00LogY ^ 2) = (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) := pow_two q11EdgeS000G007082P00LogY
  have hBridge10 : (q11EdgeS000G007082P00LogY ^ 2) = N3.frac (1994399595818355720289) (353328615786533537644641) := hBridge9.trans hBridge8
  have hInt11 : (44109936848766077911684021573603282647947431996249238780476451704466721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15585302929205927442459098805851188763189193827171441940642398741913431485530424070141308492161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7932983161328227162219085227870486432526301031820257517094497569 : Int) * (1994399595818355720289 : Int) * (15585302929205927442459098805851188763189193827171441940642398741913431485530424070141308492161 : Int) = (15821538410586838063427012509020594792760081226805266783721082277525418843557554477441 : Int) * 44109936848766077911684021573603282647947431996249238780476451704466721 * 353328615786533537644641 := rfl
  have hBridge15 : (q11EdgeS000G007082P00LogP3 * (q11EdgeS000G007082P00LogY ^ 2)) = N3.frac (15821538410586838063427012509020594792760081226805266783721082277525418843557554477441) (15585302929205927442459098805851188763189193827171441940642398741913431485530424070141308492161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15585302929205927442459098805851188763189193827171441940642398741913431485530424070141308492161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15585302929205927442459098805851188763189193827171441940642398741913431485530424070141308492161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15821538410586838063427012509020594792760081226805266783721082277525418843557554477441 : Int) * 15585302929205927442459098805851188763189193827171441940642398741913431485530424070141308492161 = (15821538410586838063427012509020594792760081226805266783721082277525418843557554477441 : Int) * 15585302929205927442459098805851188763189193827171441940642398741913431485530424070141308492161 := rfl
  have hBridge19 : (q11EdgeS000G007082P00LogP3 * (q11EdgeS000G007082P00LogY ^ 2)) = q11EdgeS000G007082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P00LogY ^ 2) 3 q11EdgeS000G007082P00LogP3 q11EdgeS000G007082P00LogP4 q11EdgeS000G007082P00LogP3_exact hBridge19
theorem q11EdgeS000G007082P00LogP5_exact : (q11EdgeS000G007082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P00LogP5 := by
  have hBridge1 : q11EdgeS000G007082P00LogP5 = N3.frac (31554469811298980008105290146629422790938776892471906172048649960389245610695501743224722938008586556500449) (5506733510590136841206289553488511655834088544789603144994856990663250635379035258572916535084982048162491351152159201) := rfl
  have hBridge2 : q11EdgeS000G007082P00LogP4 = N3.frac (15821538410586838063427012509020594792760081226805266783721082277525418843557554477441) (15585302929205927442459098805851188763189193827171441940642398741913431485530424070141308492161) := rfl
  have hBridge3 : q11EdgeS000G007082P00LogY = N3.frac (44658701233) (594414515121) := rfl
  have hInt4 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44658701233 : Int) * (44658701233 : Int) * (353328615786533537644641 : Int) = (1994399595818355720289 : Int) * 594414515121 * 594414515121 := rfl
  have hBridge8 : (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) = N3.frac (1994399595818355720289) (353328615786533537644641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P00LogY ^ 2) = (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) := pow_two q11EdgeS000G007082P00LogY
  have hBridge10 : (q11EdgeS000G007082P00LogY ^ 2) = N3.frac (1994399595818355720289) (353328615786533537644641) := hBridge9.trans hBridge8
  have hInt11 : (15585302929205927442459098805851188763189193827171441940642398741913431485530424070141308492161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5506733510590136841206289553488511655834088544789603144994856990663250635379035258572916535084982048162491351152159201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15821538410586838063427012509020594792760081226805266783721082277525418843557554477441 : Int) * (1994399595818355720289 : Int) * (5506733510590136841206289553488511655834088544789603144994856990663250635379035258572916535084982048162491351152159201 : Int) = (31554469811298980008105290146629422790938776892471906172048649960389245610695501743224722938008586556500449 : Int) * 15585302929205927442459098805851188763189193827171441940642398741913431485530424070141308492161 * 353328615786533537644641 := rfl
  have hBridge15 : (q11EdgeS000G007082P00LogP4 * (q11EdgeS000G007082P00LogY ^ 2)) = N3.frac (31554469811298980008105290146629422790938776892471906172048649960389245610695501743224722938008586556500449) (5506733510590136841206289553488511655834088544789603144994856990663250635379035258572916535084982048162491351152159201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5506733510590136841206289553488511655834088544789603144994856990663250635379035258572916535084982048162491351152159201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5506733510590136841206289553488511655834088544789603144994856990663250635379035258572916535084982048162491351152159201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31554469811298980008105290146629422790938776892471906172048649960389245610695501743224722938008586556500449 : Int) * 5506733510590136841206289553488511655834088544789603144994856990663250635379035258572916535084982048162491351152159201 = (31554469811298980008105290146629422790938776892471906172048649960389245610695501743224722938008586556500449 : Int) * 5506733510590136841206289553488511655834088544789603144994856990663250635379035258572916535084982048162491351152159201 := rfl
  have hBridge19 : (q11EdgeS000G007082P00LogP4 * (q11EdgeS000G007082P00LogY ^ 2)) = q11EdgeS000G007082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P00LogY ^ 2) 4 q11EdgeS000G007082P00LogP4 q11EdgeS000G007082P00LogP5 q11EdgeS000G007082P00LogP4_exact hBridge19
theorem q11EdgeS000G007082P00LogP6_exact : (q11EdgeS000G007082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P00LogP6 := by
  have hBridge1 : q11EdgeS000G007082P00LogP6 = N3.frac (62932221837917193022841370081059227205428322017780343644751343678420775185411008755559230432880458400333417249629882136546909761) (1945686528802131471714646701251390914370748640897175936253769158694957555064516631428053966266617897244995378068537650411970003647702996491841) := rfl
  have hBridge2 : q11EdgeS000G007082P00LogP5 = N3.frac (31554469811298980008105290146629422790938776892471906172048649960389245610695501743224722938008586556500449) (5506733510590136841206289553488511655834088544789603144994856990663250635379035258572916535084982048162491351152159201) := rfl
  have hBridge3 : q11EdgeS000G007082P00LogY = N3.frac (44658701233) (594414515121) := rfl
  have hInt4 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44658701233 : Int) * (44658701233 : Int) * (353328615786533537644641 : Int) = (1994399595818355720289 : Int) * 594414515121 * 594414515121 := rfl
  have hBridge8 : (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) = N3.frac (1994399595818355720289) (353328615786533537644641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P00LogY ^ 2) = (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) := pow_two q11EdgeS000G007082P00LogY
  have hBridge10 : (q11EdgeS000G007082P00LogY ^ 2) = N3.frac (1994399595818355720289) (353328615786533537644641) := hBridge9.trans hBridge8
  have hInt11 : (5506733510590136841206289553488511655834088544789603144994856990663250635379035258572916535084982048162491351152159201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1945686528802131471714646701251390914370748640897175936253769158694957555064516631428053966266617897244995378068537650411970003647702996491841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31554469811298980008105290146629422790938776892471906172048649960389245610695501743224722938008586556500449 : Int) * (1994399595818355720289 : Int) * (1945686528802131471714646701251390914370748640897175936253769158694957555064516631428053966266617897244995378068537650411970003647702996491841 : Int) = (62932221837917193022841370081059227205428322017780343644751343678420775185411008755559230432880458400333417249629882136546909761 : Int) * 5506733510590136841206289553488511655834088544789603144994856990663250635379035258572916535084982048162491351152159201 * 353328615786533537644641 := rfl
  have hBridge15 : (q11EdgeS000G007082P00LogP5 * (q11EdgeS000G007082P00LogY ^ 2)) = N3.frac (62932221837917193022841370081059227205428322017780343644751343678420775185411008755559230432880458400333417249629882136546909761) (1945686528802131471714646701251390914370748640897175936253769158694957555064516631428053966266617897244995378068537650411970003647702996491841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1945686528802131471714646701251390914370748640897175936253769158694957555064516631428053966266617897244995378068537650411970003647702996491841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1945686528802131471714646701251390914370748640897175936253769158694957555064516631428053966266617897244995378068537650411970003647702996491841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62932221837917193022841370081059227205428322017780343644751343678420775185411008755559230432880458400333417249629882136546909761 : Int) * 1945686528802131471714646701251390914370748640897175936253769158694957555064516631428053966266617897244995378068537650411970003647702996491841 = (62932221837917193022841370081059227205428322017780343644751343678420775185411008755559230432880458400333417249629882136546909761 : Int) * 1945686528802131471714646701251390914370748640897175936253769158694957555064516631428053966266617897244995378068537650411970003647702996491841 := rfl
  have hBridge19 : (q11EdgeS000G007082P00LogP5 * (q11EdgeS000G007082P00LogY ^ 2)) = q11EdgeS000G007082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P00LogY ^ 2) 5 q11EdgeS000G007082P00LogP5 q11EdgeS000G007082P00LogP6 q11EdgeS000G007082P00LogP5_exact hBridge19
def q11EdgeS000G007082P00LogPositive : QI := ⟨((844886276209 : Rat) / 549755813888), ((422443138105 : Rat) / 274877906944)⟩
theorem q11EdgeS000G007082P00LogPositive_exact : logPos q11EdgeS000G007082P00LogArgument q11EdgeS000G007082P00LogK = q11EdgeS000G007082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G007082P00LogArgument q11EdgeS000G007082P00LogK q11EdgeS000G007082P00LogDown q11EdgeS000G007082P00LogUp q11EdgeS000G007082P00LogY q11EdgeS000G007082P00LogH0 q11EdgeS000G007082P00LogP6 q11EdgeS000G007082P00LogPositive
    q11EdgeS000G007082P00LogDown_exact q11EdgeS000G007082P00LogUp_exact q11EdgeS000G007082P00LogY_exact q11EdgeS000G007082P00LogH0_exact q11EdgeS000G007082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P00LogDown = N3.frac (319536608177) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G007082P00LogUp = N3.frac (1278146432709) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G007082P00LogY = N3.frac (44658701233) (594414515121) := rfl
  have hBridge7 : q11EdgeS000G007082P00LogH0 = N3.frac (101147380593993329783641419727524245045529179158231979864865450321186407722625805158673752684532078507343964314388848732) (100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685) := rfl
  have hBridge8 : q11EdgeS000G007082P00LogP6 = N3.frac (62932221837917193022841370081059227205428322017780343644751343678420775185411008755559230432880458400333417249629882136546909761) (1945686528802131471714646701251390914370748640897175936253769158694957555064516631428053966266617897244995378068537650411970003647702996491841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (319536608177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319536608176 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G007082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (594414515121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594414515120 rfl
  have hInt15 : (0 : Int) * 594414515121 ≤ (44658701233 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44658701233 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G007082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (60010176042629968998895711590660689582353903841525028147225800562636944761412947540012022411464621459270774034431892362834585935885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44658701233 : Int) * (101147380593993329783641419727524245045529179158231979864865450321186407722625805158673752684532078507343964314388848732 : Int) * (60010176042629968998895711590660689582353903841525028147225800562636944761412947540012022411464621459270774034431892362834585935885 : Int) = (4517110650447690189202482694415457526252168094411212421291097859637867672585269766837281279657449794463974698682105278509218886556 : Int) * 594414515121 * 100956781027485842088781975147289380356958289987809390991572378162159594981948979740503469809891337549645674771122918685 := rfl
  have hBridge21 : (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogH0) = N3.frac (4517110650447690189202482694415457526252168094411212421291097859637867672585269766837281279657449794463974698682105278509218886556) (60010176042629968998895711590660689582353903841525028147225800562636944761412947540012022411464621459270774034431892362834585935885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (60010176042629968998895711590660689582353903841525028147225800562636944761412947540012022411464621459270774034431892362834585935885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60010176042629968998895711590660689582353903841525028147225800562636944761412947540012022411464621459270774034431892362834585935885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4517110650447690189202482694415457526252168094411212421291097859637867672585269766837281279657449794463974698682105278509218886556 : Int) * (60010176042629968998895711590660689582353903841525028147225800562636944761412947540012022411464621459270774034431892362834585935885 : Int) = (9034221300895380378404965388830915052504336188822424842582195719275735345170539533674562559314899588927949397364210557018437773112 : Int) * 1 * 60010176042629968998895711590660689582353903841525028147225800562636944761412947540012022411464621459270774034431892362834585935885 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogH0)) = N3.frac (9034221300895380378404965388830915052504336188822424842582195719275735345170539533674562559314899588927949397364210557018437773112) (60010176042629968998895711590660689582353903841525028147225800562636944761412947540012022411464621459270774034431892362834585935885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1945686528802131471714646701251390914370748640897175936253769158694957555064516631428053966266617897244995378068537650411970003647702996491841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1156544314595380579710555845398167674292513384204664584566513399674327296241350311342546968154992567999464529398495884975163755612645977965116432047627761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44658701233 : Int) * (62932221837917193022841370081059227205428322017780343644751343678420775185411008755559230432880458400333417249629882136546909761 : Int) * (1156544314595380579710555845398167674292513384204664584566513399674327296241350311342546968154992567999464529398495884975163755612645977965116432047627761 : Int) = (2810471292988422074201064891202409019945088948788568080651020545909896628265530420323666799737409651304575188537149486165052153305910435313 : Int) * 594414515121 * 1945686528802131471714646701251390914370748640897175936253769158694957555064516631428053966266617897244995378068537650411970003647702996491841 := rfl
  have hBridge31 : (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogP6) = N3.frac (2810471292988422074201064891202409019945088948788568080651020545909896628265530420323666799737409651304575188537149486165052153305910435313) (1156544314595380579710555845398167674292513384204664584566513399674327296241350311342546968154992567999464529398495884975163755612645977965116432047627761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (594414515121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (44658701233 : Int) * (44658701233 : Int) * (353328615786533537644641 : Int) = (1994399595818355720289 : Int) * 594414515121 * 594414515121 := rfl
  have hBridge36 : (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) = N3.frac (1994399595818355720289) (353328615786533537644641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G007082P00LogY ^ 2) = (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogY) := pow_two q11EdgeS000G007082P00LogY
  have hBridge38 : (q11EdgeS000G007082P00LogY ^ 2) = N3.frac (1994399595818355720289) (353328615786533537644641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 353328615786533537644641 - (1994399595818355720289 : Int) * 1) * (353328615786533537644641 : Int) = (351334216190715181924352 : Int) * 1 * 353328615786533537644641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G007082P00LogY ^ 2)) = N3.frac (351334216190715181924352) (353328615786533537644641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1156544314595380579710555845398167674292513384204664584566513399674327296241350311342546968154992567999464529398495884975163755612645977965116432047627761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (353328615786533537644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1150016081640230966051666956171241881998522347140113432136611599917964503663854269201111443333354400346185346757294989916337121376062929473812946319572992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (351334216190715181924352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2810471292988422074201064891202409019945088948788568080651020545909896628265530420323666799737409651304575188537149486165052153305910435313 : Int) * 353328615786533537644641 * (1150016081640230966051666956171241881998522347140113432136611599917964503663854269201111443333354400346185346757294989916337121376062929473812946319572992 : Int) = (2810471292988422074201064891202409019945088948788568080651020545909896628265530420323666799737409651304575188537149486165052153305910435313 : Int) * 1156544314595380579710555845398167674292513384204664584566513399674327296241350311342546968154992567999464529398495884975163755612645977965116432047627761 * (351334216190715181924352 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogP6) / ((1 : Rat) - (q11EdgeS000G007082P00LogY ^ 2))) = N3.frac (2810471292988422074201064891202409019945088948788568080651020545909896628265530420323666799737409651304575188537149486165052153305910435313) (1150016081640230966051666956171241881998522347140113432136611599917964503663854269201111443333354400346185346757294989916337121376062929473812946319572992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1150016081640230966051666956171241881998522347140113432136611599917964503663854269201111443333354400346185346757294989916337121376062929473812946319572992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (575008040820115483025833478085620940999261173570056716068305799958982251831927134600555721666677200173092673378647494958168560688031464736906473159786496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2810471292988422074201064891202409019945088948788568080651020545909896628265530420323666799737409651304575188537149486165052153305910435313 : Int) * (575008040820115483025833478085620940999261173570056716068305799958982251831927134600555721666677200173092673378647494958168560688031464736906473159786496 : Int) = (2810471292988422074201064891202409019945088948788568080651020545909896628265530420323666799737409651304575188537149486165052153305910435313 : Int) * 1 * 1150016081640230966051666956171241881998522347140113432136611599917964503663854269201111443333354400346185346757294989916337121376062929473812946319572992 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogP6) / ((1 : Rat) - (q11EdgeS000G007082P00LogY ^ 2)))) = N3.frac (2810471292988422074201064891202409019945088948788568080651020545909896628265530420323666799737409651304575188537149486165052153305910435313) (575008040820115483025833478085620940999261173570056716068305799958982251831927134600555721666677200173092673378647494958168560688031464736906473159786496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G007082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G007082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G007082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G007082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1278146432709 : Int) * 274877906944 - (319536608177 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G007082P00LogUp - q11EdgeS000G007082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278146432708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (319536608177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1278146432708 : Int) = (1 : Int) * 1099511627776 * (319536608177 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G007082P00LogUp - q11EdgeS000G007082P00LogDown) / q11EdgeS000G007082P00LogDown) = N3.frac (1) (1278146432708) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (60010176042629968998895711590660689582353903841525028147225800562636944761412947540012022411464621459270774034431892362834585935885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (575008040820115483025833478085620940999261173570056716068305799958982251831927134600555721666677200173092673378647494958168560688031464736906473159786496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((9034221300895380378404965388830915052504336188822424842582195719275735345170539533674562559314899588927949397364210557018437773112 : Int) * 575008040820115483025833478085620940999261173570056716068305799958982251831927134600555721666677200173092673378647494958168560688031464736906473159786496 - (2810471292988422074201064891202409019945088948788568080651020545909896628265530420323666799737409651304575188537149486165052153305910435313 : Int) * 60010176042629968998895711590660689582353903841525028147225800562636944761412947540012022411464621459270774034431892362834585935885) * (31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280 : Int) = (4761046589465158007399601093158883149685813419350369368262035994924528059952898544875674610923880343558169858375717617280950986604323927975666683511492921 : Int) * 60010176042629968998895711590660689582353903841525028147225800562636944761412947540012022411464621459270774034431892362834585935885 * 575008040820115483025833478085620940999261173570056716068305799958982251831927134600555721666677200173092673378647494958168560688031464736906473159786496 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogP6) / ((1 : Rat) - (q11EdgeS000G007082P00LogY ^ 2))))) = N3.frac (4761046589465158007399601093158883149685813419350369368262035994924528059952898544875674610923880343558169858375717617280950986604323927975666683511492921) (31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G007082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3016037201414714008943637971373477149482666449199020326972658061766054520679091682723099202315067864372262672026215765256812175544903808644281008128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4761046589465158007399601093158883149685813419350369368262035994924528059952898544875674610923880343558169858375717617280950986604323927975666683511492921 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280) * (3016037201414714008943637971373477149482666449199020326972658061766054520679091682723099202315067864372262672026215765256812175544903808644281008128000000000000000000000 : Int) = (4635164150407683074081140244515636375425035118870574686881025727043116169272641665415590032726385527883156702289911299702309423961867353167437553718800542822465407398377 : Int) * 31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogP6) / ((1 : Rat) - (q11EdgeS000G007082P00LogY ^ 2))))) + ((q11EdgeS000G007082P00LogK : Rat) * L2.lo)) = N3.frac (4635164150407683074081140244515636375425035118870574686881025727043116169272641665415590032726385527883156702289911299702309423961867353167437553718800542822465407398377) (3016037201414714008943637971373477149482666449199020326972658061766054520679091682723099202315067864372262672026215765256812175544903808644281008128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (60010176042629968998895711590660689582353903841525028147225800562636944761412947540012022411464621459270774034431892362834585935885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (575008040820115483025833478085620940999261173570056716068305799958982251831927134600555721666677200173092673378647494958168560688031464736906473159786496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((9034221300895380378404965388830915052504336188822424842582195719275735345170539533674562559314899588927949397364210557018437773112 : Int) * 575008040820115483025833478085620940999261173570056716068305799958982251831927134600555721666677200173092673378647494958168560688031464736906473159786496 + (2810471292988422074201064891202409019945088948788568080651020545909896628265530420323666799737409651304575188537149486165052153305910435313 : Int) * 60010176042629968998895711590660689582353903841525028147225800562636944761412947540012022411464621459270774034431892362834585935885) * (31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280 : Int) = (4761046589465467159241829819587045266823845684342563328046402737413399672212948633504783819270115946906140973437361120551690073047802083712530333659377351 : Int) * 60010176042629968998895711590660689582353903841525028147225800562636944761412947540012022411464621459270774034431892362834585935885 * 575008040820115483025833478085620940999261173570056716068305799958982251831927134600555721666677200173092673378647494958168560688031464736906473159786496 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogP6) / ((1 : Rat) - (q11EdgeS000G007082P00LogY ^ 2))))) = N3.frac (4761046589465467159241829819587045266823845684342563328046402737413399672212948633504783819270115946906140973437361120551690073047802083712530333659377351) (31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278146432708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4761046589465467159241829819587045266823845684342563328046402737413399672212948633504783819270115946906140973437361120551690073047802083712530333659377351 : Int) * 1278146432708 + (1 : Int) * 31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280) * (31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280 : Int) = (4761046589490210366620738467780301357197913121218309047953341498628549843721167264922860023983906214525730695481705546518393204789027688107953785929805511 : Int) * 31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280 * 1278146432708 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogP6) / ((1 : Rat) - (q11EdgeS000G007082P00LogY ^ 2))))) + ((q11EdgeS000G007082P00LogUp - q11EdgeS000G007082P00LogDown) / q11EdgeS000G007082P00LogDown)) = N3.frac (4761046589490210366620738467780301357197913121218309047953341498628549843721167264922860023983906214525730695481705546518393204789027688107953785929805511) (31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G007082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3016037201414714008943637971373477149482666449199020326972658061766054520679091682723099202315067864372262672026215765256812175544903808644281008128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4761046589490210366620738467780301357197913121218309047953341498628549843721167264922860023983906214525730695481705546518393204789027688107953785929805511 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280) * (3016037201414714008943637971373477149482666449199020326972658061766054520679091682723099202315067864372262672026215765256812175544903808644281008128000000000000000000000 : Int) = (4635164150410072253242630518860236186086822283983771821204262596168170340122993223914227562172180382597895735654142640230462119832872886822383465516705134489741762383383 : Int) * 31625442245106351566420841294709151754959364546353119383756818997744023850755992403030564691667246009520097035825612222699270837841730560529856023788257280 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogP6) / ((1 : Rat) - (q11EdgeS000G007082P00LogY ^ 2))))) + ((q11EdgeS000G007082P00LogUp - q11EdgeS000G007082P00LogDown) / q11EdgeS000G007082P00LogDown)) + ((q11EdgeS000G007082P00LogK : Rat) * L2.hi)) = N3.frac (4635164150410072253242630518860236186086822283983771821204262596168170340122993223914227562172180382597895735654142640230462119832872886822383465516705134489741762383383) (3016037201414714008943637971373477149482666449199020326972658061766054520679091682723099202315067864372262672026215765256812175544903808644281008128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3016037201414714008943637971373477149482666449199020326972658061766054520679091682723099202315067864372262672026215765256812175544903808644281008128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689772552418 : Int) * 3016037201414714008943637971373477149482666449199020326972658061766054520679091682723099202315067864372262672026215765256812175544903808644281008128000000000000000000000 ≤ (4635164150407683074081140244515636375425035118870574686881025727043116169272641665415590032726385527883156702289911299702309423961867353167437553718800542822465407398377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1528859365485690959225907798972793299789719067484765661339878415171476083808988587117263186532120636381178330747383834206083728585762845297062959497333470040488570519552 rfl
  have hInt114 : (4635164150407683074081140244515636375425035118870574686881025727043116169272641665415590032726385527883156702289911299702309423961867353167437553718800542822465407398377 : Int) * 1099511627776 < ((1689772552418 : Int)+1) * 3016037201414714008943637971373477149482666449199020326972658061766054520679091682723099202315067864372262672026215765256812175544903808644281008128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1487177835929023049717730172400683849692947381714254665632779646594578436870103095605836015782947227991084341278831931050728446959140963347218048630666529959511429480447 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogP6) / ((1 : Rat) - (q11EdgeS000G007082P00LogY ^ 2))))) + ((q11EdgeS000G007082P00LogK : Rat) * L2.lo))) = N3.frac (1689772552418) 1099511627776 := root129_rdn_cert (1689772552418 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3016037201414714008943637971373477149482666449199020326972658061766054520679091682723099202315067864372262672026215765256812175544903808644281008128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689772552420 : Int)-1) * 3016037201414714008943637971373477149482666449199020326972658061766054520679091682723099202315067864372262672026215765256812175544903808644281008128000000000000000000000 < (4635164150410072253242630518860236186086822283983771821204262596168170340122993223914227562172180382597895735654142640230462119832872886822383465516705134489741762383383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1139752432969647268906019203642321865182913077606435447273408649253473749825333583543195849785195485359690377864898260361239983893989230803382281400964332040447703646207 rfl
  have hInt118 : (4635164150410072253242630518860236186086822283983771821204262596168170340122993223914227562172180382597895735654142640230462119832872886822383465516705134489741762383383 : Int) * 1099511627776 ≤ (1689772552420 : Int) * 3016037201414714008943637971373477149482666449199020326972658061766054520679091682723099202315067864372262672026215765256812175544903808644281008128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1876284768445066740037618767731155284299753371592584879699249412512580770853758099179903352529872379012572294161317504895572191650914577840898726727035667959552296353792 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogP6) / ((1 : Rat) - (q11EdgeS000G007082P00LogY ^ 2))))) + ((q11EdgeS000G007082P00LogUp - q11EdgeS000G007082P00LogDown) / q11EdgeS000G007082P00LogDown)) + ((q11EdgeS000G007082P00LogK : Rat) * L2.hi))) = N3.frac (1689772552420) 1099511627776 := root129_rup_cert (1689772552420 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G007082P00LogPositive.lo = N3.frac (844886276209) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G007082P00LogPositive.hi = N3.frac (422443138105) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689772552418 : Int) * 549755813888 = (844886276209 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogP6) / ((1 : Rat) - (q11EdgeS000G007082P00LogY ^ 2))))) + ((q11EdgeS000G007082P00LogK : Rat) * L2.lo))) = q11EdgeS000G007082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689772552420 : Int) * 274877906944 = (422443138105 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082P00LogY * q11EdgeS000G007082P00LogP6) / ((1 : Rat) - (q11EdgeS000G007082P00LogY ^ 2))))) + ((q11EdgeS000G007082P00LogUp - q11EdgeS000G007082P00LogDown) / q11EdgeS000G007082P00LogDown)) + ((q11EdgeS000G007082P00LogK : Rat) * L2.hi))) = q11EdgeS000G007082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G007082P00LogValue : QI := ⟨((844886276209 : Rat) / 549755813888), ((422443138105 : Rat) / 274877906944)⟩
theorem q11EdgeS000G007082P00LogValue_exact : logI q11EdgeS000G007082P00LogArgument = q11EdgeS000G007082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G007082P00LogArgument q11EdgeS000G007082P00LogK q11EdgeS000G007082P00LogPositive q11EdgeS000G007082P00LogValue q11EdgeS000G007082P00LogK_exact q11EdgeS000G007082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P00LogArgument = N3.frac (116254434468420514958045565644377502873460561) (25001654585010863733774739594080414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001654585010863733774739594080414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001654585010863733774739594080414024999999 rfl
  have hInt7 : (0 : Int) * 25001654585010863733774739594080414025000000 < (116254434468420514958045565644377502873460561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116254434468420514958045565644377502873460560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G007082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P00LogPositive.lo = N3.frac (844886276209) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G007082P00LogPositive.hi = N3.frac (422443138105) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G007082P00LogValue.lo = N3.frac (844886276209) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G007082P00LogValue.hi = N3.frac (422443138105) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (844886276209 : Int) * 549755813888 = (844886276209 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G007082P00LogPositive.lo = q11EdgeS000G007082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (422443138105 : Int) * 274877906944 = (422443138105 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G007082P00LogPositive.hi = q11EdgeS000G007082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G007082P00AtanMagnitude : Rat := ((3593977928201145710973 : Rat) / 21955340650000000000)
def q11EdgeS000G007082P00AtanReduced : Rat := ((21955340650000000000 : Rat) / 3593977928201145710973)
def q11EdgeS000G007082P00AtanRatio : Rat := ((21955340650000000000 : Rat) / 3593977928201145710973)
def q11EdgeS000G007082P00AtanDown : Rat := ((6716833775 : Rat) / 1099511627776)
def q11EdgeS000G007082P00AtanUp : Rat := ((419802111 : Rat) / 68719476736)
def q11EdgeS000G007082P00AtanIndex : Nat := 0
theorem q11EdgeS000G007082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G007082P00AtanArgument = q11EdgeS000G007082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G007082P00AtanArgument = N3.frac (3593977928201145710973) (21955340650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21955340650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955340649999999999 rfl
  have hInt5 : (0 : Int) * 21955340650000000000 ≤ (3593977928201145710973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3593977928201145710973 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G007082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G007082P00AtanMagnitude = N3.frac (3593977928201145710973) (21955340650000000000) := rfl
  have hInt8 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3593977928201145710973 : Int) * 21955340650000000000 = (3593977928201145710973 : Int) * 21955340650000000000 := rfl
  have hBridge11 : q11EdgeS000G007082P00AtanArgument = q11EdgeS000G007082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G007082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G007082P00AtanMagnitude = q11EdgeS000G007082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G007082P00AtanMagnitude = N3.frac (3593977928201145710973) (21955340650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21955340650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955340649999999999 rfl
  have hInt5 : (1 : Int) * 21955340650000000000 < (3593977928201145710973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3572022587551145710972 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G007082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3593977928201145710973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3593977928201145710973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21955340650000000000 * (3593977928201145710973 : Int) = (21955340650000000000 : Int) * 1 * (3593977928201145710973 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G007082P00AtanMagnitude) = N3.frac (21955340650000000000) (3593977928201145710973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G007082P00AtanReduced = N3.frac (21955340650000000000) (3593977928201145710973) := rfl
  have hInt14 : (3593977928201145710973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3593977928201145710973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21955340650000000000 : Int) * 3593977928201145710973 = (21955340650000000000 : Int) * 3593977928201145710973 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G007082P00AtanMagnitude) = q11EdgeS000G007082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G007082P00AtanIndex_exact : atIdx q11EdgeS000G007082P00AtanReduced = q11EdgeS000G007082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G007082P00AtanReduced = N3.frac (21955340650000000000) (3593977928201145710973) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3593977928201145710973 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3593977928201145710972 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21955340650000000000 : Int) * 8 < (1 : Int) * 3593977928201145710973 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3418335203001145710972 rfl
  have hBridge13 : q11EdgeS000G007082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G007082P00AtanIndex]
theorem q11EdgeS000G007082P00AtanRatio_exact : (q11EdgeS000G007082P00AtanReduced - (q11EdgeS000G007082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G007082P00AtanReduced * ((q11EdgeS000G007082P00AtanIndex : Rat) / 4)) = q11EdgeS000G007082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G007082P00AtanReduced = N3.frac (21955340650000000000) (3593977928201145710973) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G007082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G007082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G007082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G007082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3593977928201145710973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3593977928201145710973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21955340650000000000 : Int) * 1 - (0 : Int) * 3593977928201145710973) * (3593977928201145710973 : Int) = (21955340650000000000 : Int) * 3593977928201145710973 * 1 := rfl
  have hBridge16 : (q11EdgeS000G007082P00AtanReduced - ((q11EdgeS000G007082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (21955340650000000000) (3593977928201145710973) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3593977928201145710973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21955340650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3593977928201145710973 * 1 := rfl
  have hBridge22 : (q11EdgeS000G007082P00AtanReduced * ((q11EdgeS000G007082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G007082P00AtanReduced * ((q11EdgeS000G007082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3593977928201145710973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3593977928201145710973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21955340650000000000 : Int) * 1 * (3593977928201145710973 : Int) = (21955340650000000000 : Int) * 3593977928201145710973 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P00AtanReduced - ((q11EdgeS000G007082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P00AtanReduced * ((q11EdgeS000G007082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21955340650000000000) (3593977928201145710973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G007082P00AtanRatio = N3.frac (21955340650000000000) (3593977928201145710973) := rfl
  have hInt35 : (3593977928201145710973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3593977928201145710973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21955340650000000000 : Int) * 3593977928201145710973 = (21955340650000000000 : Int) * 3593977928201145710973 := rfl
  have hBridge38 : ((q11EdgeS000G007082P00AtanReduced - ((q11EdgeS000G007082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P00AtanReduced * ((q11EdgeS000G007082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G007082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G007082P00AtanDown_exact : rdn q11EdgeS000G007082P00AtanRatio = q11EdgeS000G007082P00AtanDown := by
  have hBridge1 : q11EdgeS000G007082P00AtanRatio = N3.frac (21955340650000000000) (3593977928201145710973) := rfl
  have hInt2 : 0 < (3593977928201145710973 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6716833775 : Int) * 3593977928201145710973 ≤ (21955340650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1712101389240165486925 rfl
  have hInt4 : (21955340650000000000 : Int) * 1099511627776 < ((6716833775 : Int)+1) * 3593977928201145710973 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1881876538960980224047 rfl
  have hBridge5 : (rdn q11EdgeS000G007082P00AtanRatio) = N3.frac (6716833775) 1099511627776 := root129_rdn_cert (6716833775 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P00AtanDown = N3.frac (6716833775) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6716833775 : Int) * 1099511627776 = (6716833775 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G007082P00AtanRatio) = q11EdgeS000G007082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G007082P00AtanUp_exact : rup q11EdgeS000G007082P00AtanRatio = q11EdgeS000G007082P00AtanUp := by
  have hBridge1 : q11EdgeS000G007082P00AtanRatio = N3.frac (21955340650000000000) (3593977928201145710973) := rfl
  have hInt2 : 0 < (3593977928201145710973 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6716833776 : Int)-1) * 3593977928201145710973 < (21955340650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1712101389240165486924 rfl
  have hInt4 : (21955340650000000000 : Int) * 1099511627776 ≤ (6716833776 : Int) * 3593977928201145710973 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1881876538960980224048 rfl
  have hBridge5 : (rup q11EdgeS000G007082P00AtanRatio) = N3.frac (6716833776) 1099511627776 := root129_rup_cert (6716833776 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P00AtanUp = N3.frac (419802111) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6716833776 : Int) * 68719476736 = (419802111 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G007082P00AtanRatio) = q11EdgeS000G007082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G007082P00AtanH0 : Rat := ((1789476905262586922429870328050759065872340507507706745965012764546447074285720865267592421842535427579252123998541583140193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G007082P00AtanH1 : Rat := ((493401957395696442053409168440586554711530899351876023010588841263727240661116439797678289213162431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G007082P00AtanH2 : Rat := ((1224392378074568079505557361907551479725097966375238228554313616316489257893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G007082P00AtanH3 : Rat := ((144684462511309954020995707408840124032333550143999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G007082P00AtanH4 : Rat := ((13297777973057272095012311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G007082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P00AtanP1 : Rat := ((45115855960980750625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G007082P00AtanP2 : Rat := ((2035440459091962329461321821788437890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G007082P00AtanP3 : Rat := ((91830638569545504352127788690107600756888883454004150390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G007082P00AtanP4 : Rat := ((4143017862508498373187381293415501141486676804395647779768681963623199462890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G007082P00AtanP5 : Rat := ((186915797128703764238657594370647253376159052095388411788021691897162223873372482872104644775390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G007082P00AtanP6 : Rat := ((8432866180090498393757424513603144420128424267788881116923512449466729666866045503475640239168108415663242340087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G007082P00AtanH6_exact : hsum (-q11EdgeS000G007082P00AtanDown ^ 2) 6 0 = q11EdgeS000G007082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G007082P00AtanDown = N3.frac (6716833775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6716833775 : Int) * (6716833775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45115855960980750625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P00AtanDown ^ 2) = (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) := pow_two q11EdgeS000G007082P00AtanDown
  have hBridge8 : (q11EdgeS000G007082P00AtanDown ^ 2) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P00AtanDown ^ 2)) = N3.frac (-45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G007082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G007082P00AtanH5_exact : hsum (-q11EdgeS000G007082P00AtanDown ^ 2) 5 1 = q11EdgeS000G007082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G007082P00AtanDown = N3.frac (6716833775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6716833775 : Int) * (6716833775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45115855960980750625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P00AtanDown ^ 2) = (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) := pow_two q11EdgeS000G007082P00AtanDown
  have hBridge8 : (q11EdgeS000G007082P00AtanDown ^ 2) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P00AtanDown ^ 2)) = N3.frac (-45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-45115855960980750625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH6)) = q11EdgeS000G007082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P00AtanDown ^ 2) 5 0 q11EdgeS000G007082P00AtanH6 q11EdgeS000G007082P00AtanH5 q11EdgeS000G007082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2889431440643988 : q11EdgeS000G007082P00AtanH4 = N3.frac (13297777973057272095012311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P00AtanH4_exact : hsum (-q11EdgeS000G007082P00AtanDown ^ 2) 4 2 = q11EdgeS000G007082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G007082P00AtanDown = N3.frac (6716833775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6716833775 : Int) * (6716833775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45115855960980750625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P00AtanDown ^ 2) = (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) := pow_two q11EdgeS000G007082P00AtanDown
  have hBridge8 : (q11EdgeS000G007082P00AtanDown ^ 2) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P00AtanDown ^ 2)) = N3.frac (-45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P00AtanH4 = N3.frac (13297777973057272095012311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2889431440643988
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-45115855960980750625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-45115855960980750625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH5) = N3.frac (-45115855960980750625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-45115855960980750625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297777973057272095012311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH5)) = N3.frac (13297777973057272095012311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297777973057272095012311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297777973057272095012311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH5)) = q11EdgeS000G007082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P00AtanDown ^ 2) 4 1 q11EdgeS000G007082P00AtanH5 q11EdgeS000G007082P00AtanH4 q11EdgeS000G007082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1bd754f03320fda0 : q11EdgeS000G007082P00AtanH3 = N3.frac (144684462511309954020995707408840124032333550143999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P00AtanH3_exact : hsum (-q11EdgeS000G007082P00AtanDown ^ 2) 3 3 = q11EdgeS000G007082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G007082P00AtanDown = N3.frac (6716833775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6716833775 : Int) * (6716833775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45115855960980750625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P00AtanDown ^ 2) = (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) := pow_two q11EdgeS000G007082P00AtanDown
  have hBridge8 : (q11EdgeS000G007082P00AtanDown ^ 2) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P00AtanDown ^ 2)) = N3.frac (-45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P00AtanH3 = N3.frac (144684462511309954020995707408840124032333550143999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1bd754f03320fda0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P00AtanH4 = N3.frac (13297777973057272095012311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2889431440643988
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-45115855960980750625 : Int) * (13297777973057272095012311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-599940635633554452727290010270701943395944375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH4) = N3.frac (-599940635633554452727290010270701943395944375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-599940635633554452727290010270701943395944375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144684462511309954020995707408840124032333550143999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH4)) = N3.frac (144684462511309954020995707408840124032333550143999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144684462511309954020995707408840124032333550143999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144684462511309954020995707408840124032333550143999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH4)) = q11EdgeS000G007082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P00AtanDown ^ 2) 3 2 q11EdgeS000G007082P00AtanH4 q11EdgeS000G007082P00AtanH3 q11EdgeS000G007082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1ea3c71d3c56c946 : q11EdgeS000G007082P00AtanH2 = N3.frac (1224392378074568079505557361907551479725097966375238228554313616316489257893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P00AtanH2_exact : hsum (-q11EdgeS000G007082P00AtanDown ^ 2) 2 4 = q11EdgeS000G007082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G007082P00AtanDown = N3.frac (6716833775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6716833775 : Int) * (6716833775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45115855960980750625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P00AtanDown ^ 2) = (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) := pow_two q11EdgeS000G007082P00AtanDown
  have hBridge8 : (q11EdgeS000G007082P00AtanDown ^ 2) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P00AtanDown ^ 2)) = N3.frac (-45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P00AtanH2 = N3.frac (1224392378074568079505557361907551479725097966375238228554313616316489257893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ea3c71d3c56c946
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P00AtanH3 = N3.frac (144684462511309954020995707408840124032333550143999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1bd754f03320fda0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-45115855960980750625 : Int) * (144684462511309954020995707408840124032333550143999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-6527563370452179133561221458210348669674831913141884791896235859249375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH3) = N3.frac (-6527563370452179133561221458210348669674831913141884791896235859249375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-6527563370452179133561221458210348669674831913141884791896235859249375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224392378074568079505557361907551479725097966375238228554313616316489257893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH3)) = N3.frac (1224392378074568079505557361907551479725097966375238228554313616316489257893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224392378074568079505557361907551479725097966375238228554313616316489257893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224392378074568079505557361907551479725097966375238228554313616316489257893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH3)) = q11EdgeS000G007082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P00AtanDown ^ 2) 2 3 q11EdgeS000G007082P00AtanH3 q11EdgeS000G007082P00AtanH2 q11EdgeS000G007082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_890bfab5705e8d95 : q11EdgeS000G007082P00AtanH1 = N3.frac (493401957395696442053409168440586554711530899351876023010588841263727240661116439797678289213162431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P00AtanH1_exact : hsum (-q11EdgeS000G007082P00AtanDown ^ 2) 1 5 = q11EdgeS000G007082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G007082P00AtanDown = N3.frac (6716833775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6716833775 : Int) * (6716833775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45115855960980750625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P00AtanDown ^ 2) = (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) := pow_two q11EdgeS000G007082P00AtanDown
  have hBridge8 : (q11EdgeS000G007082P00AtanDown ^ 2) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P00AtanDown ^ 2)) = N3.frac (-45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P00AtanH1 = N3.frac (493401957395696442053409168440586554711530899351876023010588841263727240661116439797678289213162431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_890bfab5705e8d95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P00AtanH2 = N3.frac (1224392378074568079505557361907551479725097966375238228554313616316489257893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ea3c71d3c56c946
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-45115855960980750625 : Int) * (1224392378074568079505557361907551479725097966375238228554313616316489257893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-11047902033786979840845684579983761693845312510766847177770143205515994211527257625952869186625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH2) = N3.frac (-11047902033786979840845684579983761693845312510766847177770143205515994211527257625952869186625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-11047902033786979840845684579983761693845312510766847177770143205515994211527257625952869186625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493401957395696442053409168440586554711530899351876023010588841263727240661116439797678289213162431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH2)) = N3.frac (493401957395696442053409168440586554711530899351876023010588841263727240661116439797678289213162431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493401957395696442053409168440586554711530899351876023010588841263727240661116439797678289213162431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493401957395696442053409168440586554711530899351876023010588841263727240661116439797678289213162431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH2)) = q11EdgeS000G007082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P00AtanDown ^ 2) 1 4 q11EdgeS000G007082P00AtanH2 q11EdgeS000G007082P00AtanH1 q11EdgeS000G007082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_461152242b514836 : q11EdgeS000G007082P00AtanH0 = N3.frac (1789476905262586922429870328050759065872340507507706745965012764546447074285720865267592421842535427579252123998541583140193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P00AtanH0_exact : hsum (-q11EdgeS000G007082P00AtanDown ^ 2) 0 6 = q11EdgeS000G007082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G007082P00AtanDown = N3.frac (6716833775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6716833775 : Int) * (6716833775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45115855960980750625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P00AtanDown ^ 2) = (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) := pow_two q11EdgeS000G007082P00AtanDown
  have hBridge8 : (q11EdgeS000G007082P00AtanDown ^ 2) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P00AtanDown ^ 2)) = N3.frac (-45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P00AtanH0 = N3.frac (1789476905262586922429870328050759065872340507507706745965012764546447074285720865267592421842535427579252123998541583140193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_461152242b514836
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P00AtanH1 = N3.frac (493401957395696442053409168440586554711530899351876023010588841263727240661116439797678289213162431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_890bfab5705e8d95
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-45115855960980750625 : Int) * (493401957395696442053409168440586554711530899351876023010588841263727240661116439797678289213162431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-22260251640730201681658147328163038145606922945148426634169536221727771950082610751807980600089605828774178572429769375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH1) = N3.frac (-22260251640730201681658147328163038145606922945148426634169536221727771950082610751807980600089605828774178572429769375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-22260251640730201681658147328163038145606922945148426634169536221727771950082610751807980600089605828774178572429769375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789476905262586922429870328050759065872340507507706745965012764546447074285720865267592421842535427579252123998541583140193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH1)) = N3.frac (1789476905262586922429870328050759065872340507507706745965012764546447074285720865267592421842535427579252123998541583140193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789476905262586922429870328050759065872340507507706745965012764546447074285720865267592421842535427579252123998541583140193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789476905262586922429870328050759065872340507507706745965012764546447074285720865267592421842535427579252123998541583140193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P00AtanDown ^ 2)) * q11EdgeS000G007082P00AtanH1)) = q11EdgeS000G007082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P00AtanDown ^ 2) 0 5 q11EdgeS000G007082P00AtanH1 q11EdgeS000G007082P00AtanH0 q11EdgeS000G007082P00AtanH1_exact hBridge33
theorem q11EdgeS000G007082P00AtanP0_exact : (q11EdgeS000G007082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G007082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fe613b1e30b0a5fa : q11EdgeS000G007082P00AtanP1 = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P00AtanP1_exact : (q11EdgeS000G007082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G007082P00AtanP1 = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe613b1e30b0a5fa
  have hBridge2 : q11EdgeS000G007082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P00AtanDown = N3.frac (6716833775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6716833775 : Int) * (6716833775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45115855960980750625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P00AtanDown ^ 2) = (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) := pow_two q11EdgeS000G007082P00AtanDown
  have hBridge10 : (q11EdgeS000G007082P00AtanDown ^ 2) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (45115855960980750625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45115855960980750625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P00AtanP0 * (q11EdgeS000G007082P00AtanDown ^ 2)) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45115855960980750625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (45115855960980750625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P00AtanP0 * (q11EdgeS000G007082P00AtanDown ^ 2)) = q11EdgeS000G007082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P00AtanDown ^ 2) 0 q11EdgeS000G007082P00AtanP0 q11EdgeS000G007082P00AtanP1 q11EdgeS000G007082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5713ecb1b6587ea8 : q11EdgeS000G007082P00AtanP2 = N3.frac (2035440459091962329461321821788437890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P00AtanP2_exact : (q11EdgeS000G007082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G007082P00AtanP2 = N3.frac (2035440459091962329461321821788437890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5713ecb1b6587ea8
  have hBridge2 : q11EdgeS000G007082P00AtanP1 = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe613b1e30b0a5fa
  have hBridge3 : q11EdgeS000G007082P00AtanDown = N3.frac (6716833775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6716833775 : Int) * (6716833775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45115855960980750625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P00AtanDown ^ 2) = (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) := pow_two q11EdgeS000G007082P00AtanDown
  have hBridge10 : (q11EdgeS000G007082P00AtanDown ^ 2) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45115855960980750625 : Int) * (45115855960980750625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2035440459091962329461321821788437890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P00AtanP1 * (q11EdgeS000G007082P00AtanDown ^ 2)) = N3.frac (2035440459091962329461321821788437890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2035440459091962329461321821788437890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2035440459091962329461321821788437890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P00AtanP1 * (q11EdgeS000G007082P00AtanDown ^ 2)) = q11EdgeS000G007082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P00AtanDown ^ 2) 1 q11EdgeS000G007082P00AtanP1 q11EdgeS000G007082P00AtanP2 q11EdgeS000G007082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_154c67918c16a9cc : q11EdgeS000G007082P00AtanP3 = N3.frac (91830638569545504352127788690107600756888883454004150390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P00AtanP3_exact : (q11EdgeS000G007082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G007082P00AtanP3 = N3.frac (91830638569545504352127788690107600756888883454004150390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_154c67918c16a9cc
  have hBridge2 : q11EdgeS000G007082P00AtanP2 = N3.frac (2035440459091962329461321821788437890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5713ecb1b6587ea8
  have hBridge3 : q11EdgeS000G007082P00AtanDown = N3.frac (6716833775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6716833775 : Int) * (6716833775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45115855960980750625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P00AtanDown ^ 2) = (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) := pow_two q11EdgeS000G007082P00AtanDown
  have hBridge10 : (q11EdgeS000G007082P00AtanDown ^ 2) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2035440459091962329461321821788437890625 : Int) * (45115855960980750625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (91830638569545504352127788690107600756888883454004150390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P00AtanP2 * (q11EdgeS000G007082P00AtanDown ^ 2)) = N3.frac (91830638569545504352127788690107600756888883454004150390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91830638569545504352127788690107600756888883454004150390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (91830638569545504352127788690107600756888883454004150390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P00AtanP2 * (q11EdgeS000G007082P00AtanDown ^ 2)) = q11EdgeS000G007082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P00AtanDown ^ 2) 2 q11EdgeS000G007082P00AtanP2 q11EdgeS000G007082P00AtanP3 q11EdgeS000G007082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_71279ebb1823d8a5 : q11EdgeS000G007082P00AtanP4 = N3.frac (4143017862508498373187381293415501141486676804395647779768681963623199462890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P00AtanP4_exact : (q11EdgeS000G007082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G007082P00AtanP4 = N3.frac (4143017862508498373187381293415501141486676804395647779768681963623199462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_71279ebb1823d8a5
  have hBridge2 : q11EdgeS000G007082P00AtanP3 = N3.frac (91830638569545504352127788690107600756888883454004150390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_154c67918c16a9cc
  have hBridge3 : q11EdgeS000G007082P00AtanDown = N3.frac (6716833775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6716833775 : Int) * (6716833775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45115855960980750625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P00AtanDown ^ 2) = (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) := pow_two q11EdgeS000G007082P00AtanDown
  have hBridge10 : (q11EdgeS000G007082P00AtanDown ^ 2) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91830638569545504352127788690107600756888883454004150390625 : Int) * (45115855960980750625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4143017862508498373187381293415501141486676804395647779768681963623199462890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P00AtanP3 * (q11EdgeS000G007082P00AtanDown ^ 2)) = N3.frac (4143017862508498373187381293415501141486676804395647779768681963623199462890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4143017862508498373187381293415501141486676804395647779768681963623199462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4143017862508498373187381293415501141486676804395647779768681963623199462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P00AtanP3 * (q11EdgeS000G007082P00AtanDown ^ 2)) = q11EdgeS000G007082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P00AtanDown ^ 2) 3 q11EdgeS000G007082P00AtanP3 q11EdgeS000G007082P00AtanP4 q11EdgeS000G007082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ad52e0ba0e848196 : q11EdgeS000G007082P00AtanP5 = N3.frac (186915797128703764238657594370647253376159052095388411788021691897162223873372482872104644775390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P00AtanP5_exact : (q11EdgeS000G007082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G007082P00AtanP5 = N3.frac (186915797128703764238657594370647253376159052095388411788021691897162223873372482872104644775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ad52e0ba0e848196
  have hBridge2 : q11EdgeS000G007082P00AtanP4 = N3.frac (4143017862508498373187381293415501141486676804395647779768681963623199462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_71279ebb1823d8a5
  have hBridge3 : q11EdgeS000G007082P00AtanDown = N3.frac (6716833775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6716833775 : Int) * (6716833775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45115855960980750625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P00AtanDown ^ 2) = (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) := pow_two q11EdgeS000G007082P00AtanDown
  have hBridge10 : (q11EdgeS000G007082P00AtanDown ^ 2) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4143017862508498373187381293415501141486676804395647779768681963623199462890625 : Int) * (45115855960980750625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (186915797128703764238657594370647253376159052095388411788021691897162223873372482872104644775390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P00AtanP4 * (q11EdgeS000G007082P00AtanDown ^ 2)) = N3.frac (186915797128703764238657594370647253376159052095388411788021691897162223873372482872104644775390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (186915797128703764238657594370647253376159052095388411788021691897162223873372482872104644775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (186915797128703764238657594370647253376159052095388411788021691897162223873372482872104644775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P00AtanP4 * (q11EdgeS000G007082P00AtanDown ^ 2)) = q11EdgeS000G007082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P00AtanDown ^ 2) 4 q11EdgeS000G007082P00AtanP4 q11EdgeS000G007082P00AtanP5 q11EdgeS000G007082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b5f7e91d93335607 : q11EdgeS000G007082P00AtanP6 = N3.frac (8432866180090498393757424513603144420128424267788881116923512449466729666866045503475640239168108415663242340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G007082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P00AtanP6_exact : (q11EdgeS000G007082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G007082P00AtanP6 = N3.frac (8432866180090498393757424513603144420128424267788881116923512449466729666866045503475640239168108415663242340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b5f7e91d93335607
  have hBridge2 : q11EdgeS000G007082P00AtanP5 = N3.frac (186915797128703764238657594370647253376159052095388411788021691897162223873372482872104644775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ad52e0ba0e848196
  have hBridge3 : q11EdgeS000G007082P00AtanDown = N3.frac (6716833775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6716833775 : Int) * (6716833775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45115855960980750625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P00AtanDown ^ 2) = (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanDown) := pow_two q11EdgeS000G007082P00AtanDown
  have hBridge10 : (q11EdgeS000G007082P00AtanDown ^ 2) = N3.frac (45115855960980750625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (186915797128703764238657594370647253376159052095388411788021691897162223873372482872104644775390625 : Int) * (45115855960980750625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8432866180090498393757424513603144420128424267788881116923512449466729666866045503475640239168108415663242340087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P00AtanP5 * (q11EdgeS000G007082P00AtanDown ^ 2)) = N3.frac (8432866180090498393757424513603144420128424267788881116923512449466729666866045503475640239168108415663242340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8432866180090498393757424513603144420128424267788881116923512449466729666866045503475640239168108415663242340087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8432866180090498393757424513603144420128424267788881116923512449466729666866045503475640239168108415663242340087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P00AtanP5 * (q11EdgeS000G007082P00AtanDown ^ 2)) = q11EdgeS000G007082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P00AtanDown ^ 2) 5 q11EdgeS000G007082P00AtanP5 q11EdgeS000G007082P00AtanP6 q11EdgeS000G007082P00AtanP5_exact hBridge19
def q11EdgeS000G007082P00AtanSeries : QI := ⟨((188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725 : Rat) / (9009 * 2 ^ 520)), ((188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G007082P00AtanShifted : QI := ⟨((188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725 : Rat) / (9009 * 2 ^ 520)), ((188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G007082P00AtanPositive : QI := ⟨((4614259615425076650904559257898648139968063271840672572726153827754055116432113698798210140200680624984769873702991539473842897188327280680581410117770127634843701017962405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4614259615427758748610820814465965578192232965381277482730900779078937164811639797335160375979647733268747099741833104276102819249552706897837035567894592375558985227422343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G007082P00AtanValue : QI := ⟨((430098018989 : Rat) / 274877906944), ((860196037979 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_61963ba6ee04002b : q11EdgeS000G007082P00AtanSeries.lo = N3.frac (188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7bbe4dd70772ddf : q11EdgeS000G007082P00AtanSeries.hi = N3.frac (188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P00AtanSeries_exact : atser q11EdgeS000G007082P00AtanRatio = q11EdgeS000G007082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G007082P00AtanRatio q11EdgeS000G007082P00AtanDown q11EdgeS000G007082P00AtanUp q11EdgeS000G007082P00AtanH0 q11EdgeS000G007082P00AtanP6 q11EdgeS000G007082P00AtanSeries
    q11EdgeS000G007082P00AtanDown_exact q11EdgeS000G007082P00AtanUp_exact q11EdgeS000G007082P00AtanH0_exact q11EdgeS000G007082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P00AtanDown = N3.frac (6716833775) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G007082P00AtanUp = N3.frac (419802111) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G007082P00AtanH0 = N3.frac (1789476905262586922429870328050759065872340507507706745965012764546447074285720865267592421842535427579252123998541583140193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_461152242b514836
  have hBridge7 : q11EdgeS000G007082P00AtanP6 = N3.frac (8432866180090498393757424513603144420128424267788881116923512449466729666866045503475640239168108415663242340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b5f7e91d93335607
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6716833775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6716833775 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G007082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (6716833775 : Int) * (1789476905262586922429870328050759065872340507507706745965012764546447074285720865267592421842535427579252123998541583140193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (12019618916850219084450258088321668408038786559128405744093142705211698264812263908051589191965989691598387155713892156378018902418575 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanH0) = N3.frac (12019618916850219084450258088321668408038786559128405744093142705211698264812263908051589191965989691598387155713892156378018902418575) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6716833775 : Int) * (8432866180090498393757424513603144420128424267788881116923512449466729666866045503475640239168108415663242340087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (56642160378487092167773118129982547387321389959414001255611572512211110565200352838432060248193428509188605175912380218505859375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanP6) = N3.frac (56642160378487092167773118129982547387321389959414001255611572512211110565200352838432060248193428509188605175912380218505859375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (56642160378487092167773118129982547387321389959414001255611572512211110565200352838432060248193428509188605175912380218505859375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (56642160378487092167773118129982547387321389959414001255611572512211110565200352838432060248193428509188605175912380218505859375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanP6) / (13 : Rat)) = N3.frac (56642160378487092167773118129982547387321389959414001255611572512211110565200352838432060248193428509188605175912380218505859375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((12019618916850219084450258088321668408038786559128405744093142705211698264812263908051589191965989691598387155713892156378018902418575 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (56642160378487092167773118129982547387321389959414001255611572512211110565200352838432060248193428509188605175912380218505859375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanH0) - ((q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanP6) / (13 : Rat))) = N3.frac (188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((12019618916850219084450258088321668408038786559128405744093142705211698264812263908051589191965989691598387155713892156378018902418575 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (56642160378487092167773118129982547387321389959414001255611572512211110565200352838432060248193428509188605175912380218505859375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (188900759456612482007883045749330575151748116018427687871214995937681287404289927866095952248361451022187728946990166872885369772668325865090454493662625596475 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanH0) + ((q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanP6) / (13 : Rat))) = N3.frac (188900759456612482007883045749330575151748116018427687871214995937681287404289927866095952248361451022187728946990166872885369772668325865090454493662625596475) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((419802111 : Int) * 1099511627776 - (6716833775 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G007082P00AtanUp - q11EdgeS000G007082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((188900759456612482007883045749330575151748116018427687871214995937681287404289927866095952248361451022187728946990166872885369772668325865090454493662625596475 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanH0) + ((q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P00AtanUp - q11EdgeS000G007082P00AtanDown)) = N3.frac (188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G007082P00AtanSeries.lo = N3.frac (188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61963ba6ee04002b
  have hBridge52 : q11EdgeS000G007082P00AtanSeries.hi = N3.frac (188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7bbe4dd70772ddf
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanH0) - ((q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanP6) / (13 : Rat))) = q11EdgeS000G007082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanH0) + ((q11EdgeS000G007082P00AtanDown * q11EdgeS000G007082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P00AtanUp - q11EdgeS000G007082P00AtanDown)) = q11EdgeS000G007082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_88eff987eaebe6a6 : q11EdgeS000G007082P00AtanShifted.lo = N3.frac (188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f530251d7033fa4 : q11EdgeS000G007082P00AtanShifted.hi = N3.frac (188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P00AtanShifted_exact : atanS q11EdgeS000G007082P00AtanReduced = q11EdgeS000G007082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G007082P00AtanReduced q11EdgeS000G007082P00AtanRatio q11EdgeS000G007082P00AtanIndex q11EdgeS000G007082P00AtanSeries q11EdgeS000G007082P00AtanShifted
    q11EdgeS000G007082P00AtanIndex_exact q11EdgeS000G007082P00AtanRatio_exact q11EdgeS000G007082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P00AtanSeries.lo = N3.frac (188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61963ba6ee04002b
  have hBridge5 : q11EdgeS000G007082P00AtanSeries.hi = N3.frac (188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7bbe4dd70772ddf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G007082P00AtanSeries.lo) = N3.frac (188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G007082P00AtanSeries.hi) = N3.frac (188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G007082P00AtanShifted.lo = N3.frac (188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88eff987eaebe6a6
  have hBridge17 : q11EdgeS000G007082P00AtanShifted.hi = N3.frac (188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f530251d7033fa4
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G007082P00AtanSeries.lo) = q11EdgeS000G007082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G007082P00AtanSeries.hi) = q11EdgeS000G007082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G007082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a437cdd743abf8c0 : q11EdgeS000G007082P00AtanPositive.lo = N3.frac (4614259615425076650904559257898648139968063271840672572726153827754055116432113698798210140200680624984769873702991539473842897188327280680581410117770127634843701017962405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f39ce370f27ff73a : q11EdgeS000G007082P00AtanPositive.hi = N3.frac (4614259615427758748610820814465965578192232965381277482730900779078937164811639797335160375979647733268747099741833104276102819249552706897837035567894592375558985227422343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P00AtanPositive_exact : atanP q11EdgeS000G007082P00AtanMagnitude = q11EdgeS000G007082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G007082P00AtanMagnitude q11EdgeS000G007082P00AtanReduced q11EdgeS000G007082P00AtanShifted q11EdgeS000G007082P00AtanPositive
    q11EdgeS000G007082P00AtanReduced_exact q11EdgeS000G007082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P00AtanMagnitude = N3.frac (3593977928201145710973) (21955340650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21955340650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955340649999999999 rfl
  have hInt7 : (1 : Int) * 21955340650000000000 < (3593977928201145710973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3572022587551145710972 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G007082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G007082P00AtanShifted.lo = N3.frac (188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88eff987eaebe6a6
  have hBridge24 : q11EdgeS000G007082P00AtanShifted.hi = N3.frac (188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f530251d7033fa4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (188900759484736314697679819761847384594954751266916808538483721035771432453554901861123220720025288704686728115169047695358122038333416677985162655986993792059 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4614259615425076650904559257898648139968063271840672572726153827754055116432113698798210140200680624984769873702991539473842897188327280680581410117770127634843701017962405557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P00AtanShifted.hi) = N3.frac (4614259615425076650904559257898648139968063271840672572726153827754055116432113698798210140200680624984769873702991539473842897188327280680581410117770127634843701017962405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (188900759456612482007883045670824540867165006273894146143059185258853840920542122125818312746436851778820039912923331368889277858932919091275895510813504502725 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4614259615427758748610820814465965578192232965381277482730900779078937164811639797335160375979647733268747099741833104276102819249552706897837035567894592375558985227422343499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P00AtanShifted.lo) = N3.frac (4614259615427758748610820814465965578192232965381277482730900779078937164811639797335160375979647733268747099741833104276102819249552706897837035567894592375558985227422343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G007082P00AtanPositive.lo = N3.frac (4614259615425076650904559257898648139968063271840672572726153827754055116432113698798210140200680624984769873702991539473842897188327280680581410117770127634843701017962405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a437cdd743abf8c0
  have hBridge46 : q11EdgeS000G007082P00AtanPositive.hi = N3.frac (4614259615427758748610820814465965578192232965381277482730900779078937164811639797335160375979647733268747099741833104276102819249552706897837035567894592375558985227422343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f39ce370f27ff73a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4614259615425076650904559257898648139968063271840672572726153827754055116432113698798210140200680624984769873702991539473842897188327280680581410117770127634843701017962405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4614259615425076650904559257898648139968063271840672572726153827754055116432113698798210140200680624984769873702991539473842897188327280680581410117770127634843701017962405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P00AtanShifted.hi) = q11EdgeS000G007082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4614259615427758748610820814465965578192232965381277482730900779078937164811639797335160375979647733268747099741833104276102819249552706897837035567894592375558985227422343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4614259615427758748610820814465965578192232965381277482730900779078937164811639797335160375979647733268747099741833104276102819249552706897837035567894592375558985227422343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P00AtanShifted.lo) = q11EdgeS000G007082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G007082P00AtanValue_exact : atanI q11EdgeS000G007082P00AtanArgument = q11EdgeS000G007082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G007082P00AtanArgument q11EdgeS000G007082P00AtanMagnitude q11EdgeS000G007082P00AtanPositive q11EdgeS000G007082P00AtanValue
    q11EdgeS000G007082P00AtanMagnitude_exact q11EdgeS000G007082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P00AtanArgument = N3.frac (3593977928201145710973) (21955340650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21955340650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955340649999999999 rfl
  have hInt7 : (0 : Int) * 21955340650000000000 ≤ (3593977928201145710973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3593977928201145710973 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G007082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P00AtanPositive.lo = N3.frac (4614259615425076650904559257898648139968063271840672572726153827754055116432113698798210140200680624984769873702991539473842897188327280680581410117770127634843701017962405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a437cdd743abf8c0
  have hBridge10 : q11EdgeS000G007082P00AtanPositive.hi = N3.frac (4614259615427758748610820814465965578192232965381277482730900779078937164811639797335160375979647733268747099741833104276102819249552706897837035567894592375558985227422343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f39ce370f27ff73a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1720392075956 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4614259615425076650904559257898648139968063271840672572726153827754055116432113698798210140200680624984769873702991539473842897188327280680581410117770127634843701017962405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 101116264411882613312168764861255892874027248879968062562524143905229925664464593739126554463420730495792303914341418798585493975539458732164568321589131200112748749737951232 rfl
  have hInt13 : (4614259615425076650904559257898648139968063271840672572726153827754055116432113698798210140200680624984769873702991539473842897188327280680581410117770127634843701017962405557 : Int) * 1099511627776 < ((1720392075956 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2847881334241751597382713833010728183357945570400229006282973049612577011516506712755211471712986324681441509816177449173618332446648691869579102183679707199887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G007082P00AtanPositive.lo) = N3.frac (1720392075956) 1099511627776 := root129_rdn_cert (1720392075956 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1720392075958 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4614259615427758748610820814465965578192232965381277482730900779078937164811639797335160375979647733268747099741833104276102819249552706897837035567894592375558985227422343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 101116280624168371559985590556414347519631780617079331911527775361346622320219111283909101566467536598340007283617019811243180967470266289743826680900216505878453218101428223 rfl
  have hInt17 : (4614259615427758748610820814465965578192232965381277482730900779078937164811639797335160375979647733268747099741833104276102819249552706897837035567894592375558985227422343499 : Int) * 1099511627776 ≤ (1720392075958 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2847881318029465839134897007315569728712341038663117736933969418156460314860752195210428924609939518578893806446901848160960645454717884311999843824368621894121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G007082P00AtanPositive.hi) = N3.frac (1720392075958) 1099511627776 := root129_rup_cert (1720392075958 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G007082P00AtanValue.lo = N3.frac (430098018989) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G007082P00AtanValue.hi = N3.frac (860196037979) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720392075956 : Int) * 274877906944 = (430098018989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G007082P00AtanPositive.lo) = q11EdgeS000G007082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720392075958 : Int) * 549755813888 = (860196037979 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G007082P00AtanPositive.hi) = q11EdgeS000G007082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G007082P00 : EV := ⟨⟨((-526390240789 : Rat) / 1099511627776), ((-526390240785 : Rat) / 1099511627776)⟩, ⟨((844886276209 : Rat) / 1099511627776), ((422443138105 : Rat) / 549755813888)⟩, ⟨((430098018989 : Rat) / 274877906944), ((860196037979 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G007082P00AtU_exact : edge q11EdgeS000G007082P00U q11EdgeS000G007082Y = q11EdgeS000G007082P00 := by
  refine q11Edge082_exact q11EdgeS000G007082P00U q11EdgeS000G007082Y q11EdgeS000G007082P00LogArgument q11EdgeS000G007082P00AtanArgument q11EdgeS000G007082P00LogValue q11EdgeS000G007082P00AtanValue q11EdgeS000G007082P00
    q11EdgeS000G007082P00LogArgument_exact q11EdgeS000G007082P00AtanArgument_exact q11EdgeS000G007082P00LogValue_exact q11EdgeS000G007082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P00U = N3.frac (10781933784603437132919) (5000165455763525405000) := rfl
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
  have hInt18 : (0 : Int) * 5000165455763525405000 ≤ (10781933784603437132919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781933784603437132919 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G007082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000033091152705081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000033091152705080 rfl
  have hInt22 : (0 : Int) * 1000033091152705081 ≤ (13173204390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13173204390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G007082P00LogValue.lo = N3.frac (844886276209) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G007082P00LogValue.hi = N3.frac (422443138105) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (844886276209 : Int) * (1099511627776 : Int) = (844886276209 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P00LogValue.lo) = N3.frac (844886276209) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (422443138105 : Int) * (549755813888 : Int) = (422443138105 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P00LogValue.hi) = N3.frac (422443138105) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G007082P00AtanValue.lo = N3.frac (430098018989) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G007082P00AtanValue.hi = N3.frac (860196037979) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((844886276209 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254625351567 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P00LogValue.lo) - (1 : Rat)) = N3.frac (-254625351567) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10781933784603437132919 : Int) * (-254625351567 : Int) * (5497740059415878738979879649280000 : Int) = (-2745353680476765031646082883934073 : Int) * 5000165455763525405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2745353680476765031646082883934073) (5497740059415878738979879649280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147554710709327632414015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13173204390000000 : Int) * (430098018989 : Int) * (2147554710709327632414015488 : Int) = (44263821186532798138359375 : Int) * 1000033091152705081 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G007082Y * q11EdgeS000G007082P00AtanValue.lo) = N3.frac (44263821186532798138359375) (2147554710709327632414015488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147554710709327632414015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2745353680476765031646082883934073 : Int) * 2147554710709327632414015488 + (44263821186532798138359375 : Int) * 5497740059415878738979879649280000) * (5497740059415878738979879649280000 : Int) = (-2632038298239241068411882883934073 : Int) * 5497740059415878738979879649280000 * 2147554710709327632414015488 := rfl
  have hBridge57 : ((q11EdgeS000G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P00AtanValue.lo)) = N3.frac (-2632038298239241068411882883934073) (5497740059415878738979879649280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((422443138105 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127312675783 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P00LogValue.hi) - (1 : Rat)) = N3.frac (-127312675783) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748870029707939369489939824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10781933784603437132919 : Int) * (-127312675783 : Int) * (2748870029707939369489939824640000 : Int) = (-1372676840232991548930739723400577 : Int) * 5000165455763525405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1372676840232991548930739723400577) (2748870029707939369489939824640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295109421418655264828030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13173204390000000 : Int) * (860196037979 : Int) * (4295109421418655264828030976 : Int) = (88527642373168511936015625 : Int) * 1000033091152705081 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G007082Y * q11EdgeS000G007082P00AtanValue.hi) = N3.frac (88527642373168511936015625) (4295109421418655264828030976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748870029707939369489939824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295109421418655264828030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748870029707939369489939824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1372676840232991548930739723400577 : Int) * 4295109421418655264828030976 + (88527642373168511936015625 : Int) * 2748870029707939369489939824640000) * (2748870029707939369489939824640000 : Int) = (-1316019149114163701291689723400577 : Int) * 2748870029707939369489939824640000 * 4295109421418655264828030976 := rfl
  have hBridge77 : ((q11EdgeS000G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P00AtanValue.hi)) = N3.frac (-1316019149114163701291689723400577) (2748870029707939369489939824640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497740059415878738979879649280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-526390240789 : Int) * 5497740059415878738979879649280000 ≤ (-2632038298239241068411882883934073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5454674293225803875314187582308352 rfl
  have hInt80 : (-2632038298239241068411882883934073 : Int) * 1099511627776 < ((-526390240789 : Int)+1) * 5497740059415878738979879649280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43065766190074863665692066971647 rfl
  have hBridge81 : (rdn ((q11EdgeS000G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P00AtanValue.lo))) = N3.frac (-526390240789) 1099511627776 := root129_rdn_cert (-526390240789 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748870029707939369489939824640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-526390240785 : Int)-1) * 2748870029707939369489939824640000 < (-1316019149114163701291689723400577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480578297539644739200600399413247 rfl
  have hInt84 : (-1316019149114163701291689723400577 : Int) * 1099511627776 ≤ (-526390240785 : Int) * 2748870029707939369489939824640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2268291732168294630289339425226752 rfl
  have hBridge85 : (rup ((q11EdgeS000G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P00AtanValue.hi))) = N3.frac (-526390240785) 1099511627776 := root129_rup_cert (-526390240785 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G007082P00.g.lo = N3.frac (-526390240789) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-526390240789 : Int) * 1099511627776 = (-526390240789 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P00AtanValue.lo))) = q11EdgeS000G007082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G007082P00.g.hi = N3.frac (-526390240785) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-526390240785 : Int) * 1099511627776 = (-526390240785 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P00AtanValue.hi))) = q11EdgeS000G007082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G007082P00.l.lo = N3.frac (844886276209) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844886276209 : Int) * 1099511627776 = (844886276209 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P00LogValue.lo) = q11EdgeS000G007082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G007082P00.l.hi = N3.frac (422443138105) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (422443138105 : Int) * 549755813888 = (422443138105 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P00LogValue.hi) = q11EdgeS000G007082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G007082P00.a.lo = N3.frac (430098018989) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (430098018989 : Int) * 274877906944 = (430098018989 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G007082P00AtanValue.lo = q11EdgeS000G007082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G007082P00.a.hi = N3.frac (860196037979) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (860196037979 : Int) * 549755813888 = (860196037979 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G007082P00AtanValue.hi = q11EdgeS000G007082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G007082P00_exact : edge (q11EdgeS000G007082X - pinnedEdge 0) q11EdgeS000G007082Y = q11EdgeS000G007082P00 := by
  rw [q11EdgeS000G007082P00U_exact]
  exact q11EdgeS000G007082P00AtU_exact

end Li2Lean.P0.Q11Data
end
