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
def q11EdgeS000G007082P06U : Rat := ((7031809692780793079169 : Rat) / 5000165455763525405000)
def q11EdgeS000G007082P06LogArgument : Rat := ((49450685888333429429506332844374208301730561 : Rat) / 25001654585010863733774739594080414025000000)
def q11EdgeS000G007082P06AtanArgument : Rat := ((2343936564260264359723 : Rat) / 21955340650000000000)
theorem q11EdgeS000G007082P06U_exact : q11EdgeS000G007082X - pinnedEdge 6 = q11EdgeS000G007082P06U := by
  have hBridge1 : q11EdgeS000G007082X = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031975148544318484169 : Int) * 32 - (32 : Int) * 5000165455763525405000) * (5000165455763525405000 : Int) = (7031809692780793079169 : Int) * 5000165455763525405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G007082X - pinnedEdge 6) = N3.frac (7031809692780793079169) (5000165455763525405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G007082P06U = N3.frac (7031809692780793079169) (5000165455763525405000) := rfl
  have hInt9 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7031809692780793079169 : Int) * 5000165455763525405000 = (7031809692780793079169 : Int) * 5000165455763525405000 := rfl
  have hBridge12 : (q11EdgeS000G007082X - pinnedEdge 6) = q11EdgeS000G007082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G007082P06LogArgument_exact : q11EdgeS000G007082P06U ^ 2 + q11EdgeS000G007082Y ^ 2 = q11EdgeS000G007082P06LogArgument := by
  have hBridge1 : q11EdgeS000G007082P06U = N3.frac (7031809692780793079169) (5000165455763525405000) := rfl
  have hInt2 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7031809692780793079169 : Int) * (7031809692780793079169 : Int) * (25001654585010863733774739594080414025000000 : Int) = (49446347555485911547703832844374208301730561 : Int) * 5000165455763525405000 * 5000165455763525405000 := rfl
  have hBridge6 : (q11EdgeS000G007082P06U * q11EdgeS000G007082P06U) = N3.frac (49446347555485911547703832844374208301730561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P06U ^ 2) = (q11EdgeS000G007082P06U * q11EdgeS000G007082P06U) := pow_two q11EdgeS000G007082P06U
  have hBridge8 : (q11EdgeS000G007082P06U ^ 2) = N3.frac (49446347555485911547703832844374208301730561) (25001654585010863733774739594080414025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49446347555485911547703832844374208301730561 : Int) * 1000066183400434549350989583763216561 + (173533313900715272100000000000000 : Int) * 25001654585010863733774739594080414025000000) * (25001654585010863733774739594080414025000000 : Int) = (49450685888333429429506332844374208301730561 : Int) * 25001654585010863733774739594080414025000000 * 1000066183400434549350989583763216561 := rfl
  have hBridge21 : ((q11EdgeS000G007082P06U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = N3.frac (49450685888333429429506332844374208301730561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G007082P06LogArgument = N3.frac (49450685888333429429506332844374208301730561) (25001654585010863733774739594080414025000000) := rfl
  have hInt23 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49450685888333429429506332844374208301730561 : Int) * 25001654585010863733774739594080414025000000 = (49450685888333429429506332844374208301730561 : Int) * 25001654585010863733774739594080414025000000 := rfl
  have hBridge26 : ((q11EdgeS000G007082P06U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = q11EdgeS000G007082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G007082P06AtanArgument_exact : q11EdgeS000G007082P06U / q11EdgeS000G007082Y = q11EdgeS000G007082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G007082P06U = N3.frac (7031809692780793079169) (5000165455763525405000) := rfl
  have hBridge2 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13173204390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7031809692780793079169 : Int) * 1000033091152705081 * (21955340650000000000 : Int) = (2343936564260264359723 : Int) * 5000165455763525405000 * (13173204390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G007082P06U / q11EdgeS000G007082Y) = N3.frac (2343936564260264359723) (21955340650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G007082P06AtanArgument = N3.frac (2343936564260264359723) (21955340650000000000) := rfl
  have hInt10 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2343936564260264359723 : Int) * 21955340650000000000 = (2343936564260264359723 : Int) * 21955340650000000000 := rfl
  have hBridge13 : (q11EdgeS000G007082P06U / q11EdgeS000G007082Y) = q11EdgeS000G007082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G007082P06LogK : Int := 1
def q11EdgeS000G007082P06LogDown : Rat := ((271840029381 : Rat) / 274877906944)
def q11EdgeS000G007082P06LogUp : Rat := ((1087360117525 : Rat) / 1099511627776)
def q11EdgeS000G007082P06LogY : Rat := ((-3037877563 : Rat) / 546717936325)
theorem q11EdgeS000G007082P06LogK_exact : logRed q11EdgeS000G007082P06LogArgument = q11EdgeS000G007082P06LogK := by
  have hBridge1 : q11EdgeS000G007082P06LogArgument = N3.frac (49450685888333429429506332844374208301730561) (25001654585010863733774739594080414025000000) := rfl
  have hInt2 : (25001654585010863733774739594080414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7310269043056266841338488408350271990072959 : Int) * 49450685888333429429506332844374208301730561 + (14458955785434717446768928991514679681520654 : Int) * 25001654585010863733774739594080414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G007082P06LogArgument.num = (49450685888333429429506332844374208301730561 : Int) ∧ q11EdgeS000G007082P06LogArgument.den = (25001654585010863733774739594080414025000000 : Nat) := N3.canonical hInt2 (-7310269043056266841338488408350271990072959) (14458955785434717446768928991514679681520654) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49450685888333429429506332844374208301730561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49450685888333429429506332844374208301730561 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49450685888333429429506332844374208301730561 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001654585010863733774739594080414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001654585010863733774739594080414025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001654585010863733774739594080414025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50003309170021727467549479188160828050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49450685888333429429506332844374208301730561 : Int) * 1 * (50003309170021727467549479188160828050000000 : Int) = (49450685888333429429506332844374208301730561 : Int) * 25001654585010863733774739594080414025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G007082P06LogArgument / pow2z (1 : Int)) = N3.frac (49450685888333429429506332844374208301730561) (50003309170021727467549479188160828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50003309170021727467549479188160828050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50003309170021727467549479188160828049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49450685888333429429506332844374208301730561 : Int) * 3 ≤ (4 : Int) * 50003309170021727467549479188160828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51661179015086621581678918219520687294808317 rfl
  have hBridge42 : (q11EdgeS000G007082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50003309170021727467549479188160828050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50003309170021727467549479188160828049999999 rfl
  have hInt45 : (2 : Int) * 50003309170021727467549479188160828050000000 ≤ (49450685888333429429506332844374208301730561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48345439324956833353420040156800968805191683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G007082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G007082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G007082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49450685888333429429506332844374208301730561 : Int) - (Nat.log2 25001654585010863733774739594080414025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G007082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G007082P06LogDown_exact : rdn (q11EdgeS000G007082P06LogArgument / pow2z q11EdgeS000G007082P06LogK) = q11EdgeS000G007082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G007082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P06LogArgument = N3.frac (49450685888333429429506332844374208301730561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50003309170021727467549479188160828050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49450685888333429429506332844374208301730561 : Int) * 1 * (50003309170021727467549479188160828050000000 : Int) = (49450685888333429429506332844374208301730561 : Int) * 25001654585010863733774739594080414025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P06LogArgument / pow2z q11EdgeS000G007082P06LogK) = N3.frac (49450685888333429429506332844374208301730561) (50003309170021727467549479188160828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50003309170021727467549479188160828050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087360117524 : Int) * 50003309170021727467549479188160828050000000 ≤ (49450685888333429429506332844374208301730561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17429083124830483494787756045905934675662336 rfl
  have hInt18 : (49450685888333429429506332844374208301730561 : Int) * 1099511627776 < ((1087360117524 : Int)+1) * 50003309170021727467549479188160828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32574226045191243972761723142254893374337663 rfl
  have hBridge19 : (rdn (q11EdgeS000G007082P06LogArgument / pow2z q11EdgeS000G007082P06LogK)) = N3.frac (1087360117524) 1099511627776 := root129_rdn_cert (1087360117524 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P06LogDown = N3.frac (271840029381) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087360117524 : Int) * 274877906944 = (271840029381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G007082P06LogArgument / pow2z q11EdgeS000G007082P06LogK)) = q11EdgeS000G007082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P06LogUp_exact : rup (q11EdgeS000G007082P06LogArgument / pow2z q11EdgeS000G007082P06LogK) = q11EdgeS000G007082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G007082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P06LogArgument = N3.frac (49450685888333429429506332844374208301730561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50003309170021727467549479188160828050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49450685888333429429506332844374208301730561 : Int) * 1 * (50003309170021727467549479188160828050000000 : Int) = (49450685888333429429506332844374208301730561 : Int) * 25001654585010863733774739594080414025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P06LogArgument / pow2z q11EdgeS000G007082P06LogK) = N3.frac (49450685888333429429506332844374208301730561) (50003309170021727467549479188160828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50003309170021727467549479188160828050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087360117525 : Int)-1) * 50003309170021727467549479188160828050000000 < (49450685888333429429506332844374208301730561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17429083124830483494787756045905934675662335 rfl
  have hInt18 : (49450685888333429429506332844374208301730561 : Int) * 1099511627776 ≤ (1087360117525 : Int) * 50003309170021727467549479188160828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32574226045191243972761723142254893374337664 rfl
  have hBridge19 : (rup (q11EdgeS000G007082P06LogArgument / pow2z q11EdgeS000G007082P06LogK)) = N3.frac (1087360117525) 1099511627776 := root129_rup_cert (1087360117525 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P06LogUp = N3.frac (1087360117525) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087360117525 : Int) * 1099511627776 = (1087360117525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G007082P06LogArgument / pow2z q11EdgeS000G007082P06LogK)) = q11EdgeS000G007082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P06LogY_exact : logCoordinate q11EdgeS000G007082P06LogDown = q11EdgeS000G007082P06LogY := by
  have hBridge1 : q11EdgeS000G007082P06LogDown = N3.frac (271840029381) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((271840029381 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-3037877563 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G007082P06LogDown - (1 : Rat)) = N3.frac (-3037877563) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((271840029381 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (546717936325 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G007082P06LogDown + (1 : Rat)) = N3.frac (546717936325) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3037877563 : Int) * 274877906944 * (546717936325 : Int) = (-3037877563 : Int) * 274877906944 * (546717936325 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G007082P06LogDown - (1 : Rat)) / (q11EdgeS000G007082P06LogDown + (1 : Rat))) = N3.frac (-3037877563) (546717936325) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G007082P06LogDown = ((q11EdgeS000G007082P06LogDown - (1 : Rat)) / (q11EdgeS000G007082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G007082P06LogDown = N3.frac (-3037877563) (546717936325) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G007082P06LogY = N3.frac (-3037877563) (546717936325) := rfl
  have hInt23 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3037877563 : Int) * 546717936325 = (-3037877563 : Int) * 546717936325 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G007082P06LogDown = q11EdgeS000G007082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G007082P06LogH0 : Rat := ((236196188856168692677168415374538507101943311886671154596610716420008600415845333845020859407457541649396254928189904516 : Rat) / 236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875)
def q11EdgeS000G007082P06LogH1 : Rat := ((263407758434182175175836605205860074780345269610644016615663433198674793461339283700585328102689 : Rat) / 790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875)
def q11EdgeS000G007082P06LogH2 : Rat := ((528755260515455714765463764627116757282196472563110986521609421716724256 : Rat) / 2643717996824142765825093933500369144615566927584542953374317033935546875)
def q11EdgeS000G007082P06LogH3 : Rat := ((8845021900562985786566563086821773414994857916543 : Rat) / 61913666454776918340306419893312663968042551953125)
def q11EdgeS000G007082P06LogH4 : Rat := ((3287988579194924308932596 : Rat) / 29591149688047208696056875)
def q11EdgeS000G007082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P06LogP1 : Rat := ((9228700087778818969 : Rat) / 298900501899466754505625)
def q11EdgeS000G007082P06LogP2 : Rat := ((85168905310168780943541659592474222961 : Rat) / 89341510035753128918191082097132271238156640625)
def q11EdgeS000G007082P06LogP3 : Rat := ((785998283911980549702871131159627208517797832092562147209 : Rat) / 26704222190142856220455494277781506511268352803884272256306232666015625)
def q11EdgeS000G007082P06LogP4 : Rat := ((7253742431732495972497292610750283380845372631043219005741369471240739607521 : Rat) / 7981905415468577050830001713624318980722388075649447672626979197790644271992804223785400390625)
def q11EdgeS000G007082P06LogP5 : Rat := ((66942613416454629344186369321192591158478198552783801599975327159231256066113186526253969865849 : Rat) / 2385795534797629389072583292638421387615754523230297071881960679077097277345720582665327529795513520722293853759765625)
def q11EdgeS000G007082P06LogP6 : Rat := ((617793302312578382223414261559820571266587625468163650123739413394244290434048227928672507252737852871940586489681 : Rat) / 713115482780518124604554692300024689081402131029772267548339842348135393959800604519428653123872210078332577258064590945735037326812744140625)
theorem q11EdgeS000G007082P06LogH6_exact : hsum (q11EdgeS000G007082P06LogY ^ 2) 6 0 = q11EdgeS000G007082P06LogH6 := by
  have hBridge1 : q11EdgeS000G007082P06LogY = N3.frac (-3037877563) (546717936325) := rfl
  have hInt2 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3037877563 : Int) * (-3037877563 : Int) * (298900501899466754505625 : Int) = (9228700087778818969 : Int) * 546717936325 * 546717936325 := rfl
  have hBridge6 : (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) = N3.frac (9228700087778818969) (298900501899466754505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P06LogY ^ 2) = (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) := pow_two q11EdgeS000G007082P06LogY
  have hBridge8 : (q11EdgeS000G007082P06LogY ^ 2) = N3.frac (9228700087778818969) (298900501899466754505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G007082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G007082P06LogH5_exact : hsum (q11EdgeS000G007082P06LogY ^ 2) 5 1 = q11EdgeS000G007082P06LogH5 := by
  have hBridge1 : q11EdgeS000G007082P06LogY = N3.frac (-3037877563) (546717936325) := rfl
  have hInt2 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3037877563 : Int) * (-3037877563 : Int) * (298900501899466754505625 : Int) = (9228700087778818969 : Int) * 546717936325 * 546717936325 := rfl
  have hBridge6 : (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) = N3.frac (9228700087778818969) (298900501899466754505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P06LogY ^ 2) = (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) := pow_two q11EdgeS000G007082P06LogY
  have hBridge8 : (q11EdgeS000G007082P06LogY ^ 2) = N3.frac (9228700087778818969) (298900501899466754505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9228700087778818969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 298900501899466754505625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH6)) = q11EdgeS000G007082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P06LogY ^ 2) 5 0 q11EdgeS000G007082P06LogH6 q11EdgeS000G007082P06LogH5 q11EdgeS000G007082P06LogH6_exact hBridge32
theorem q11EdgeS000G007082P06LogH4_exact : hsum (q11EdgeS000G007082P06LogY ^ 2) 4 2 = q11EdgeS000G007082P06LogH4 := by
  have hBridge1 : q11EdgeS000G007082P06LogY = N3.frac (-3037877563) (546717936325) := rfl
  have hInt2 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3037877563 : Int) * (-3037877563 : Int) * (298900501899466754505625 : Int) = (9228700087778818969 : Int) * 546717936325 * 546717936325 := rfl
  have hBridge6 : (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) = N3.frac (9228700087778818969) (298900501899466754505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P06LogY ^ 2) = (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) := pow_two q11EdgeS000G007082P06LogY
  have hBridge8 : (q11EdgeS000G007082P06LogY ^ 2) = N3.frac (9228700087778818969) (298900501899466754505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P06LogH4 = N3.frac (3287988579194924308932596) (29591149688047208696056875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3287905520894134299561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9228700087778818969 : Int) * (1 : Int) * (3287905520894134299561875 : Int) = (9228700087778818969 : Int) * 298900501899466754505625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH5) = N3.frac (9228700087778818969) (3287905520894134299561875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3287905520894134299561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29591149688047208696056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3287905520894134299561875 + (9228700087778818969 : Int) * 9) * (29591149688047208696056875 : Int) = (3287988579194924308932596 : Int) * 9 * 3287905520894134299561875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH5)) = N3.frac (3287988579194924308932596) (29591149688047208696056875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29591149688047208696056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29591149688047208696056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3287988579194924308932596 : Int) * 29591149688047208696056875 = (3287988579194924308932596 : Int) * 29591149688047208696056875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH5)) = q11EdgeS000G007082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P06LogY ^ 2) 4 1 q11EdgeS000G007082P06LogH5 q11EdgeS000G007082P06LogH4 q11EdgeS000G007082P06LogH5_exact hBridge32
theorem q11EdgeS000G007082P06LogH3_exact : hsum (q11EdgeS000G007082P06LogY ^ 2) 3 3 = q11EdgeS000G007082P06LogH3 := by
  have hBridge1 : q11EdgeS000G007082P06LogY = N3.frac (-3037877563) (546717936325) := rfl
  have hInt2 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3037877563 : Int) * (-3037877563 : Int) * (298900501899466754505625 : Int) = (9228700087778818969 : Int) * 546717936325 * 546717936325 := rfl
  have hBridge6 : (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) = N3.frac (9228700087778818969) (298900501899466754505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P06LogY ^ 2) = (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) := pow_two q11EdgeS000G007082P06LogY
  have hBridge8 : (q11EdgeS000G007082P06LogY ^ 2) = N3.frac (9228700087778818969) (298900501899466754505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P06LogH3 = N3.frac (8845021900562985786566563086821773414994857916543) (61913666454776918340306419893312663968042551953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P06LogH4 = N3.frac (3287988579194924308932596) (29591149688047208696056875) := rfl
  have hInt19 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29591149688047208696056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8844809493539559762900917127616094852577507421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9228700087778818969 : Int) * (3287988579194924308932596 : Int) * (8844809493539559762900917127616094852577507421875 : Int) = (30343860489431952235137029382651773907213524 : Int) * 298900501899466754505625 * 29591149688047208696056875 := rfl
  have hBridge23 : ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH4) = N3.frac (30343860489431952235137029382651773907213524) (8844809493539559762900917127616094852577507421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8844809493539559762900917127616094852577507421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61913666454776918340306419893312663968042551953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8844809493539559762900917127616094852577507421875 + (30343860489431952235137029382651773907213524 : Int) * 7) * (61913666454776918340306419893312663968042551953125 : Int) = (8845021900562985786566563086821773414994857916543 : Int) * 7 * 8844809493539559762900917127616094852577507421875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH4)) = N3.frac (8845021900562985786566563086821773414994857916543) (61913666454776918340306419893312663968042551953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61913666454776918340306419893312663968042551953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61913666454776918340306419893312663968042551953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8845021900562985786566563086821773414994857916543 : Int) * 61913666454776918340306419893312663968042551953125 = (8845021900562985786566563086821773414994857916543 : Int) * 61913666454776918340306419893312663968042551953125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH4)) = q11EdgeS000G007082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P06LogY ^ 2) 3 2 q11EdgeS000G007082P06LogH4 q11EdgeS000G007082P06LogH3 q11EdgeS000G007082P06LogH4_exact hBridge32
theorem q11EdgeS000G007082P06LogH2_exact : hsum (q11EdgeS000G007082P06LogY ^ 2) 2 4 = q11EdgeS000G007082P06LogH2 := by
  have hBridge1 : q11EdgeS000G007082P06LogY = N3.frac (-3037877563) (546717936325) := rfl
  have hInt2 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3037877563 : Int) * (-3037877563 : Int) * (298900501899466754505625 : Int) = (9228700087778818969 : Int) * 546717936325 * 546717936325 := rfl
  have hBridge6 : (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) = N3.frac (9228700087778818969) (298900501899466754505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P06LogY ^ 2) = (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) := pow_two q11EdgeS000G007082P06LogY
  have hBridge8 : (q11EdgeS000G007082P06LogY ^ 2) = N3.frac (9228700087778818969) (298900501899466754505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P06LogH2 = N3.frac (528755260515455714765463764627116757282196472563110986521609421716724256) (2643717996824142765825093933500369144615566927584542953374317033935546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P06LogH3 = N3.frac (8845021900562985786566563086821773414994857916543) (61913666454776918340306419893312663968042551953125) := rfl
  have hInt19 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61913666454776918340306419893312663968042551953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2643717996824142765825093933500369144615566927584542953374317033935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9228700087778818969 : Int) * (8845021900562985786566563086821773414994857916543 : Int) * (2643717996824142765825093933500369144615566927584542953374317033935546875 : Int) = (11661150627161600444977927042928359083087046202395846746014929614881 : Int) * 298900501899466754505625 * 61913666454776918340306419893312663968042551953125 := rfl
  have hBridge23 : ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH3) = N3.frac (11661150627161600444977927042928359083087046202395846746014929614881) (2643717996824142765825093933500369144615566927584542953374317033935546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2643717996824142765825093933500369144615566927584542953374317033935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2643717996824142765825093933500369144615566927584542953374317033935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2643717996824142765825093933500369144615566927584542953374317033935546875 + (11661150627161600444977927042928359083087046202395846746014929614881 : Int) * 5) * (2643717996824142765825093933500369144615566927584542953374317033935546875 : Int) = (528755260515455714765463764627116757282196472563110986521609421716724256 : Int) * 5 * 2643717996824142765825093933500369144615566927584542953374317033935546875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH3)) = N3.frac (528755260515455714765463764627116757282196472563110986521609421716724256) (2643717996824142765825093933500369144615566927584542953374317033935546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2643717996824142765825093933500369144615566927584542953374317033935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2643717996824142765825093933500369144615566927584542953374317033935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (528755260515455714765463764627116757282196472563110986521609421716724256 : Int) * 2643717996824142765825093933500369144615566927584542953374317033935546875 = (528755260515455714765463764627116757282196472563110986521609421716724256 : Int) * 2643717996824142765825093933500369144615566927584542953374317033935546875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH3)) = q11EdgeS000G007082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P06LogY ^ 2) 2 3 q11EdgeS000G007082P06LogH3 q11EdgeS000G007082P06LogH2 q11EdgeS000G007082P06LogH3_exact hBridge32
theorem q11EdgeS000G007082P06LogH1_exact : hsum (q11EdgeS000G007082P06LogY ^ 2) 1 5 = q11EdgeS000G007082P06LogH1 := by
  have hBridge1 : q11EdgeS000G007082P06LogY = N3.frac (-3037877563) (546717936325) := rfl
  have hInt2 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3037877563 : Int) * (-3037877563 : Int) * (298900501899466754505625 : Int) = (9228700087778818969 : Int) * 546717936325 * 546717936325 := rfl
  have hBridge6 : (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) = N3.frac (9228700087778818969) (298900501899466754505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P06LogY ^ 2) = (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) := pow_two q11EdgeS000G007082P06LogY
  have hBridge8 : (q11EdgeS000G007082P06LogY ^ 2) = N3.frac (9228700087778818969) (298900501899466754505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P06LogH1 = N3.frac (263407758434182175175836605205860074780345269610644016615663433198674793461339283700585328102689) (790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P06LogH2 = N3.frac (528755260515455714765463764627116757282196472563110986521609421716724256) (2643717996824142765825093933500369144615566927584542953374317033935546875) := rfl
  have hInt19 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2643717996824142765825093933500369144615566927584542953374317033935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9228700087778818969 : Int) * (528755260515455714765463764627116757282196472563110986521609421716724256 : Int) * (790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875 : Int) = (4879723719132498446548656257548416506463114212243418973119671583532485576744315667115212064 : Int) * 298900501899466754505625 * 2643717996824142765825093933500369144615566927584542953374317033935546875 := rfl
  have hBridge23 : ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH2) = N3.frac (4879723719132498446548656257548416506463114212243418973119671583532485576744315667115212064) (790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875 + (4879723719132498446548656257548416506463114212243418973119671583532485576744315667115212064 : Int) * 3) * (790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875 : Int) = (263407758434182175175836605205860074780345269610644016615663433198674793461339283700585328102689 : Int) * 3 * 790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH2)) = N3.frac (263407758434182175175836605205860074780345269610644016615663433198674793461339283700585328102689) (790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (263407758434182175175836605205860074780345269610644016615663433198674793461339283700585328102689 : Int) * 790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875 = (263407758434182175175836605205860074780345269610644016615663433198674793461339283700585328102689 : Int) * 790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH2)) = q11EdgeS000G007082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P06LogY ^ 2) 1 4 q11EdgeS000G007082P06LogH2 q11EdgeS000G007082P06LogH1 q11EdgeS000G007082P06LogH2_exact hBridge32
theorem q11EdgeS000G007082P06LogH0_exact : hsum (q11EdgeS000G007082P06LogY ^ 2) 0 6 = q11EdgeS000G007082P06LogH0 := by
  have hBridge1 : q11EdgeS000G007082P06LogY = N3.frac (-3037877563) (546717936325) := rfl
  have hInt2 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3037877563 : Int) * (-3037877563 : Int) * (298900501899466754505625 : Int) = (9228700087778818969 : Int) * 546717936325 * 546717936325 := rfl
  have hBridge6 : (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) = N3.frac (9228700087778818969) (298900501899466754505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P06LogY ^ 2) = (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) := pow_two q11EdgeS000G007082P06LogY
  have hBridge8 : (q11EdgeS000G007082P06LogY ^ 2) = N3.frac (9228700087778818969) (298900501899466754505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P06LogH0 = N3.frac (236196188856168692677168415374538507101943311886671154596610716420008600415845333845020859407457541649396254928189904516) (236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P06LogH1 = N3.frac (263407758434182175175836605205860074780345269610644016615663433198674793461339283700585328102689) (790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875) := rfl
  have hInt19 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9228700087778818969 : Int) * (263407758434182175175836605205860074780345269610644016615663433198674793461339283700585328102689 : Int) * (236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875 : Int) = (2430911203383158982669403334789727983614086871744480296609191375969958618996161153433957701703097889163405973107641 : Int) * 298900501899466754505625 * 790208636131389128032170169648807579091516419489295319590070940581273782927287618154754638671875 := rfl
  have hBridge23 : ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH1) = N3.frac (2430911203383158982669403334789727983614086871744480296609191375969958618996161153433957701703097889163405973107641) (236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875 + (2430911203383158982669403334789727983614086871744480296609191375969958618996161153433957701703097889163405973107641 : Int) * 1) * (236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875 : Int) = (236196188856168692677168415374538507101943311886671154596610716420008600415845333845020859407457541649396254928189904516 : Int) * 1 * 236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH1)) = N3.frac (236196188856168692677168415374538507101943311886671154596610716420008600415845333845020859407457541649396254928189904516) (236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (236196188856168692677168415374538507101943311886671154596610716420008600415845333845020859407457541649396254928189904516 : Int) * 236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875 = (236196188856168692677168415374538507101943311886671154596610716420008600415845333845020859407457541649396254928189904516 : Int) * 236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P06LogY ^ 2) * q11EdgeS000G007082P06LogH1)) = q11EdgeS000G007082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P06LogY ^ 2) 0 5 q11EdgeS000G007082P06LogH1 q11EdgeS000G007082P06LogH0 q11EdgeS000G007082P06LogH1_exact hBridge32
theorem q11EdgeS000G007082P06LogP0_exact : (q11EdgeS000G007082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P06LogP0 := by
  have hBridge1 : q11EdgeS000G007082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G007082P06LogP1_exact : (q11EdgeS000G007082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P06LogP1 := by
  have hBridge1 : q11EdgeS000G007082P06LogP1 = N3.frac (9228700087778818969) (298900501899466754505625) := rfl
  have hBridge2 : q11EdgeS000G007082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P06LogY = N3.frac (-3037877563) (546717936325) := rfl
  have hInt4 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3037877563 : Int) * (-3037877563 : Int) * (298900501899466754505625 : Int) = (9228700087778818969 : Int) * 546717936325 * 546717936325 := rfl
  have hBridge8 : (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) = N3.frac (9228700087778818969) (298900501899466754505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P06LogY ^ 2) = (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) := pow_two q11EdgeS000G007082P06LogY
  have hBridge10 : (q11EdgeS000G007082P06LogY ^ 2) = N3.frac (9228700087778818969) (298900501899466754505625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9228700087778818969 : Int) * (298900501899466754505625 : Int) = (9228700087778818969 : Int) * 1 * 298900501899466754505625 := rfl
  have hBridge15 : (q11EdgeS000G007082P06LogP0 * (q11EdgeS000G007082P06LogY ^ 2)) = N3.frac (9228700087778818969) (298900501899466754505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9228700087778818969 : Int) * 298900501899466754505625 = (9228700087778818969 : Int) * 298900501899466754505625 := rfl
  have hBridge19 : (q11EdgeS000G007082P06LogP0 * (q11EdgeS000G007082P06LogY ^ 2)) = q11EdgeS000G007082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P06LogY ^ 2) 0 q11EdgeS000G007082P06LogP0 q11EdgeS000G007082P06LogP1 q11EdgeS000G007082P06LogP0_exact hBridge19
theorem q11EdgeS000G007082P06LogP2_exact : (q11EdgeS000G007082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P06LogP2 := by
  have hBridge1 : q11EdgeS000G007082P06LogP2 = N3.frac (85168905310168780943541659592474222961) (89341510035753128918191082097132271238156640625) := rfl
  have hBridge2 : q11EdgeS000G007082P06LogP1 = N3.frac (9228700087778818969) (298900501899466754505625) := rfl
  have hBridge3 : q11EdgeS000G007082P06LogY = N3.frac (-3037877563) (546717936325) := rfl
  have hInt4 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3037877563 : Int) * (-3037877563 : Int) * (298900501899466754505625 : Int) = (9228700087778818969 : Int) * 546717936325 * 546717936325 := rfl
  have hBridge8 : (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) = N3.frac (9228700087778818969) (298900501899466754505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P06LogY ^ 2) = (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) := pow_two q11EdgeS000G007082P06LogY
  have hBridge10 : (q11EdgeS000G007082P06LogY ^ 2) = N3.frac (9228700087778818969) (298900501899466754505625) := hBridge9.trans hBridge8
  have hInt11 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (89341510035753128918191082097132271238156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9228700087778818969 : Int) * (9228700087778818969 : Int) * (89341510035753128918191082097132271238156640625 : Int) = (85168905310168780943541659592474222961 : Int) * 298900501899466754505625 * 298900501899466754505625 := rfl
  have hBridge15 : (q11EdgeS000G007082P06LogP1 * (q11EdgeS000G007082P06LogY ^ 2)) = N3.frac (85168905310168780943541659592474222961) (89341510035753128918191082097132271238156640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (89341510035753128918191082097132271238156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (89341510035753128918191082097132271238156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85168905310168780943541659592474222961 : Int) * 89341510035753128918191082097132271238156640625 = (85168905310168780943541659592474222961 : Int) * 89341510035753128918191082097132271238156640625 := rfl
  have hBridge19 : (q11EdgeS000G007082P06LogP1 * (q11EdgeS000G007082P06LogY ^ 2)) = q11EdgeS000G007082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P06LogY ^ 2) 1 q11EdgeS000G007082P06LogP1 q11EdgeS000G007082P06LogP2 q11EdgeS000G007082P06LogP1_exact hBridge19
theorem q11EdgeS000G007082P06LogP3_exact : (q11EdgeS000G007082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P06LogP3 := by
  have hBridge1 : q11EdgeS000G007082P06LogP3 = N3.frac (785998283911980549702871131159627208517797832092562147209) (26704222190142856220455494277781506511268352803884272256306232666015625) := rfl
  have hBridge2 : q11EdgeS000G007082P06LogP2 = N3.frac (85168905310168780943541659592474222961) (89341510035753128918191082097132271238156640625) := rfl
  have hBridge3 : q11EdgeS000G007082P06LogY = N3.frac (-3037877563) (546717936325) := rfl
  have hInt4 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3037877563 : Int) * (-3037877563 : Int) * (298900501899466754505625 : Int) = (9228700087778818969 : Int) * 546717936325 * 546717936325 := rfl
  have hBridge8 : (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) = N3.frac (9228700087778818969) (298900501899466754505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P06LogY ^ 2) = (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) := pow_two q11EdgeS000G007082P06LogY
  have hBridge10 : (q11EdgeS000G007082P06LogY ^ 2) = N3.frac (9228700087778818969) (298900501899466754505625) := hBridge9.trans hBridge8
  have hInt11 : (89341510035753128918191082097132271238156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26704222190142856220455494277781506511268352803884272256306232666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85168905310168780943541659592474222961 : Int) * (9228700087778818969 : Int) * (26704222190142856220455494277781506511268352803884272256306232666015625 : Int) = (785998283911980549702871131159627208517797832092562147209 : Int) * 89341510035753128918191082097132271238156640625 * 298900501899466754505625 := rfl
  have hBridge15 : (q11EdgeS000G007082P06LogP2 * (q11EdgeS000G007082P06LogY ^ 2)) = N3.frac (785998283911980549702871131159627208517797832092562147209) (26704222190142856220455494277781506511268352803884272256306232666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26704222190142856220455494277781506511268352803884272256306232666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26704222190142856220455494277781506511268352803884272256306232666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (785998283911980549702871131159627208517797832092562147209 : Int) * 26704222190142856220455494277781506511268352803884272256306232666015625 = (785998283911980549702871131159627208517797832092562147209 : Int) * 26704222190142856220455494277781506511268352803884272256306232666015625 := rfl
  have hBridge19 : (q11EdgeS000G007082P06LogP2 * (q11EdgeS000G007082P06LogY ^ 2)) = q11EdgeS000G007082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P06LogY ^ 2) 2 q11EdgeS000G007082P06LogP2 q11EdgeS000G007082P06LogP3 q11EdgeS000G007082P06LogP2_exact hBridge19
theorem q11EdgeS000G007082P06LogP4_exact : (q11EdgeS000G007082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P06LogP4 := by
  have hBridge1 : q11EdgeS000G007082P06LogP4 = N3.frac (7253742431732495972497292610750283380845372631043219005741369471240739607521) (7981905415468577050830001713624318980722388075649447672626979197790644271992804223785400390625) := rfl
  have hBridge2 : q11EdgeS000G007082P06LogP3 = N3.frac (785998283911980549702871131159627208517797832092562147209) (26704222190142856220455494277781506511268352803884272256306232666015625) := rfl
  have hBridge3 : q11EdgeS000G007082P06LogY = N3.frac (-3037877563) (546717936325) := rfl
  have hInt4 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3037877563 : Int) * (-3037877563 : Int) * (298900501899466754505625 : Int) = (9228700087778818969 : Int) * 546717936325 * 546717936325 := rfl
  have hBridge8 : (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) = N3.frac (9228700087778818969) (298900501899466754505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P06LogY ^ 2) = (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) := pow_two q11EdgeS000G007082P06LogY
  have hBridge10 : (q11EdgeS000G007082P06LogY ^ 2) = N3.frac (9228700087778818969) (298900501899466754505625) := hBridge9.trans hBridge8
  have hInt11 : (26704222190142856220455494277781506511268352803884272256306232666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7981905415468577050830001713624318980722388075649447672626979197790644271992804223785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (785998283911980549702871131159627208517797832092562147209 : Int) * (9228700087778818969 : Int) * (7981905415468577050830001713624318980722388075649447672626979197790644271992804223785400390625 : Int) = (7253742431732495972497292610750283380845372631043219005741369471240739607521 : Int) * 26704222190142856220455494277781506511268352803884272256306232666015625 * 298900501899466754505625 := rfl
  have hBridge15 : (q11EdgeS000G007082P06LogP3 * (q11EdgeS000G007082P06LogY ^ 2)) = N3.frac (7253742431732495972497292610750283380845372631043219005741369471240739607521) (7981905415468577050830001713624318980722388075649447672626979197790644271992804223785400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7981905415468577050830001713624318980722388075649447672626979197790644271992804223785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7981905415468577050830001713624318980722388075649447672626979197790644271992804223785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7253742431732495972497292610750283380845372631043219005741369471240739607521 : Int) * 7981905415468577050830001713624318980722388075649447672626979197790644271992804223785400390625 = (7253742431732495972497292610750283380845372631043219005741369471240739607521 : Int) * 7981905415468577050830001713624318980722388075649447672626979197790644271992804223785400390625 := rfl
  have hBridge19 : (q11EdgeS000G007082P06LogP3 * (q11EdgeS000G007082P06LogY ^ 2)) = q11EdgeS000G007082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P06LogY ^ 2) 3 q11EdgeS000G007082P06LogP3 q11EdgeS000G007082P06LogP4 q11EdgeS000G007082P06LogP3_exact hBridge19
theorem q11EdgeS000G007082P06LogP5_exact : (q11EdgeS000G007082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P06LogP5 := by
  have hBridge1 : q11EdgeS000G007082P06LogP5 = N3.frac (66942613416454629344186369321192591158478198552783801599975327159231256066113186526253969865849) (2385795534797629389072583292638421387615754523230297071881960679077097277345720582665327529795513520722293853759765625) := rfl
  have hBridge2 : q11EdgeS000G007082P06LogP4 = N3.frac (7253742431732495972497292610750283380845372631043219005741369471240739607521) (7981905415468577050830001713624318980722388075649447672626979197790644271992804223785400390625) := rfl
  have hBridge3 : q11EdgeS000G007082P06LogY = N3.frac (-3037877563) (546717936325) := rfl
  have hInt4 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3037877563 : Int) * (-3037877563 : Int) * (298900501899466754505625 : Int) = (9228700087778818969 : Int) * 546717936325 * 546717936325 := rfl
  have hBridge8 : (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) = N3.frac (9228700087778818969) (298900501899466754505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P06LogY ^ 2) = (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) := pow_two q11EdgeS000G007082P06LogY
  have hBridge10 : (q11EdgeS000G007082P06LogY ^ 2) = N3.frac (9228700087778818969) (298900501899466754505625) := hBridge9.trans hBridge8
  have hInt11 : (7981905415468577050830001713624318980722388075649447672626979197790644271992804223785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2385795534797629389072583292638421387615754523230297071881960679077097277345720582665327529795513520722293853759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7253742431732495972497292610750283380845372631043219005741369471240739607521 : Int) * (9228700087778818969 : Int) * (2385795534797629389072583292638421387615754523230297071881960679077097277345720582665327529795513520722293853759765625 : Int) = (66942613416454629344186369321192591158478198552783801599975327159231256066113186526253969865849 : Int) * 7981905415468577050830001713624318980722388075649447672626979197790644271992804223785400390625 * 298900501899466754505625 := rfl
  have hBridge15 : (q11EdgeS000G007082P06LogP4 * (q11EdgeS000G007082P06LogY ^ 2)) = N3.frac (66942613416454629344186369321192591158478198552783801599975327159231256066113186526253969865849) (2385795534797629389072583292638421387615754523230297071881960679077097277345720582665327529795513520722293853759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2385795534797629389072583292638421387615754523230297071881960679077097277345720582665327529795513520722293853759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2385795534797629389072583292638421387615754523230297071881960679077097277345720582665327529795513520722293853759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66942613416454629344186369321192591158478198552783801599975327159231256066113186526253969865849 : Int) * 2385795534797629389072583292638421387615754523230297071881960679077097277345720582665327529795513520722293853759765625 = (66942613416454629344186369321192591158478198552783801599975327159231256066113186526253969865849 : Int) * 2385795534797629389072583292638421387615754523230297071881960679077097277345720582665327529795513520722293853759765625 := rfl
  have hBridge19 : (q11EdgeS000G007082P06LogP4 * (q11EdgeS000G007082P06LogY ^ 2)) = q11EdgeS000G007082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P06LogY ^ 2) 4 q11EdgeS000G007082P06LogP4 q11EdgeS000G007082P06LogP5 q11EdgeS000G007082P06LogP4_exact hBridge19
theorem q11EdgeS000G007082P06LogP6_exact : (q11EdgeS000G007082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P06LogP6 := by
  have hBridge1 : q11EdgeS000G007082P06LogP6 = N3.frac (617793302312578382223414261559820571266587625468163650123739413394244290434048227928672507252737852871940586489681) (713115482780518124604554692300024689081402131029772267548339842348135393959800604519428653123872210078332577258064590945735037326812744140625) := rfl
  have hBridge2 : q11EdgeS000G007082P06LogP5 = N3.frac (66942613416454629344186369321192591158478198552783801599975327159231256066113186526253969865849) (2385795534797629389072583292638421387615754523230297071881960679077097277345720582665327529795513520722293853759765625) := rfl
  have hBridge3 : q11EdgeS000G007082P06LogY = N3.frac (-3037877563) (546717936325) := rfl
  have hInt4 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3037877563 : Int) * (-3037877563 : Int) * (298900501899466754505625 : Int) = (9228700087778818969 : Int) * 546717936325 * 546717936325 := rfl
  have hBridge8 : (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) = N3.frac (9228700087778818969) (298900501899466754505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P06LogY ^ 2) = (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) := pow_two q11EdgeS000G007082P06LogY
  have hBridge10 : (q11EdgeS000G007082P06LogY ^ 2) = N3.frac (9228700087778818969) (298900501899466754505625) := hBridge9.trans hBridge8
  have hInt11 : (2385795534797629389072583292638421387615754523230297071881960679077097277345720582665327529795513520722293853759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (713115482780518124604554692300024689081402131029772267548339842348135393959800604519428653123872210078332577258064590945735037326812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66942613416454629344186369321192591158478198552783801599975327159231256066113186526253969865849 : Int) * (9228700087778818969 : Int) * (713115482780518124604554692300024689081402131029772267548339842348135393959800604519428653123872210078332577258064590945735037326812744140625 : Int) = (617793302312578382223414261559820571266587625468163650123739413394244290434048227928672507252737852871940586489681 : Int) * 2385795534797629389072583292638421387615754523230297071881960679077097277345720582665327529795513520722293853759765625 * 298900501899466754505625 := rfl
  have hBridge15 : (q11EdgeS000G007082P06LogP5 * (q11EdgeS000G007082P06LogY ^ 2)) = N3.frac (617793302312578382223414261559820571266587625468163650123739413394244290434048227928672507252737852871940586489681) (713115482780518124604554692300024689081402131029772267548339842348135393959800604519428653123872210078332577258064590945735037326812744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (713115482780518124604554692300024689081402131029772267548339842348135393959800604519428653123872210078332577258064590945735037326812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (713115482780518124604554692300024689081402131029772267548339842348135393959800604519428653123872210078332577258064590945735037326812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (617793302312578382223414261559820571266587625468163650123739413394244290434048227928672507252737852871940586489681 : Int) * 713115482780518124604554692300024689081402131029772267548339842348135393959800604519428653123872210078332577258064590945735037326812744140625 = (617793302312578382223414261559820571266587625468163650123739413394244290434048227928672507252737852871940586489681 : Int) * 713115482780518124604554692300024689081402131029772267548339842348135393959800604519428653123872210078332577258064590945735037326812744140625 := rfl
  have hBridge19 : (q11EdgeS000G007082P06LogP5 * (q11EdgeS000G007082P06LogY ^ 2)) = q11EdgeS000G007082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P06LogY ^ 2) 5 q11EdgeS000G007082P06LogP5 q11EdgeS000G007082P06LogP6 q11EdgeS000G007082P06LogP5_exact hBridge19
def q11EdgeS000G007082P06LogPositive : QI := ⟨((749904228033 : Rat) / 1099511627776), ((749904228035 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082P06LogPositive_exact : logPos q11EdgeS000G007082P06LogArgument q11EdgeS000G007082P06LogK = q11EdgeS000G007082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G007082P06LogArgument q11EdgeS000G007082P06LogK q11EdgeS000G007082P06LogDown q11EdgeS000G007082P06LogUp q11EdgeS000G007082P06LogY q11EdgeS000G007082P06LogH0 q11EdgeS000G007082P06LogP6 q11EdgeS000G007082P06LogPositive
    q11EdgeS000G007082P06LogDown_exact q11EdgeS000G007082P06LogUp_exact q11EdgeS000G007082P06LogY_exact q11EdgeS000G007082P06LogH0_exact q11EdgeS000G007082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P06LogDown = N3.frac (271840029381) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G007082P06LogUp = N3.frac (1087360117525) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G007082P06LogY = N3.frac (-3037877563) (546717936325) := rfl
  have hBridge7 : q11EdgeS000G007082P06LogH0 = N3.frac (236196188856168692677168415374538507101943311886671154596610716420008600415845333845020859407457541649396254928189904516) (236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875) := rfl
  have hBridge8 : q11EdgeS000G007082P06LogP6 = N3.frac (617793302312578382223414261559820571266587625468163650123739413394244290434048227928672507252737852871940586489681) (713115482780518124604554692300024689081402131029772267548339842348135393959800604519428653123872210078332577258064590945735037326812744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (271840029381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271840029380 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G007082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (546717936325 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546717936324 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3037877563 : Int) * 1 < (0 : Int) * 546717936325 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3037877562 rfl
  have hBridge16 : q11EdgeS000G007082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G007082P06LogY) = N3.frac (3037877563) (546717936325) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3037877563) (546717936325))
  have hInt18 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129131363916518006943497391095407179238859794274826976497743576919522796675131124521961579086781297027999834295629270076751708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3037877563 : Int) * (236196188856168692677168415374538507101943311886671154596610716420008600415845333845020859407457541649396254928189904516 : Int) * (129131363916518006943497391095407179238859794274826976497743576919522796675131124521961579086781297027999834295629270076751708984375 : Int) = (-717535102592265505627012331438574772204509740878429499308348011257699811470329009366033388060892740651838895342576287132268774508 : Int) * 546717936325 * 236193757944965309518185745971203717373959697799799410116314107228632630457226337683867425449755838551507091522216796875 := rfl
  have hBridge22 : (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogH0) = N3.frac (-717535102592265505627012331438574772204509740878429499308348011257699811470329009366033388060892740651838895342576287132268774508) (129131363916518006943497391095407179238859794274826976497743576919522796675131124521961579086781297027999834295629270076751708984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (129131363916518006943497391095407179238859794274826976497743576919522796675131124521961579086781297027999834295629270076751708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129131363916518006943497391095407179238859794274826976497743576919522796675131124521961579086781297027999834295629270076751708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-717535102592265505627012331438574772204509740878429499308348011257699811470329009366033388060892740651838895342576287132268774508 : Int) * (129131363916518006943497391095407179238859794274826976497743576919522796675131124521961579086781297027999834295629270076751708984375 : Int) = (-1435070205184531011254024662877149544409019481756858998616696022515399622940658018732066776121785481303677790685152574264537549016 : Int) * 1 * 129131363916518006943497391095407179238859794274826976497743576919522796675131124521961579086781297027999834295629270076751708984375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogH0)) = N3.frac (-1435070205184531011254024662877149544409019481756858998616696022515399622940658018732066776121785481303677790685152574264537549016) (129131363916518006943497391095407179238859794274826976497743576919522796675131124521961579086781297027999834295629270076751708984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (713115482780518124604554692300024689081402131029772267548339842348135393959800604519428653123872210078332577258064590945735037326812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (389873025107170941998061348069864865761133933014054341248744125788348424797393056511349501603957679287042853235547700125407539667561908066272735595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3037877563 : Int) * (617793302312578382223414261559820571266587625468163650123739413394244290434048227928672507252737852871940586489681 : Int) * (389873025107170941998061348069864865761133933014054341248744125788348424797393056511349501603957679287042853235547700125407539667561908066272735595703125 : Int) = (1876780411667057880035348238446792295756609038983181723523090137609156403250450642884424174158047093560463419966062840927403 : Int) * 546717936325 * 713115482780518124604554692300024689081402131029772267548339842348135393959800604519428653123872210078332577258064590945735037326812744140625 := rfl
  have hBridge32 : ((-q11EdgeS000G007082P06LogY) * q11EdgeS000G007082P06LogP6) = N3.frac (1876780411667057880035348238446792295756609038983181723523090137609156403250450642884424174158047093560463419966062840927403) (389873025107170941998061348069864865761133933014054341248744125788348424797393056511349501603957679287042853235547700125407539667561908066272735595703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (546717936325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3037877563 : Int) * (-3037877563 : Int) * (298900501899466754505625 : Int) = (9228700087778818969 : Int) * 546717936325 * 546717936325 := rfl
  have hBridge37 : (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) = N3.frac (9228700087778818969) (298900501899466754505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G007082P06LogY ^ 2) = (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogY) := pow_two q11EdgeS000G007082P06LogY
  have hBridge39 : (q11EdgeS000G007082P06LogY ^ 2) = N3.frac (9228700087778818969) (298900501899466754505625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 298900501899466754505625 - (9228700087778818969 : Int) * 1) * (298900501899466754505625 : Int) = (298891273199378975686656 : Int) * 1 * 298900501899466754505625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G007082P06LogY ^ 2)) = N3.frac (298891273199378975686656) (298900501899466754505625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (389873025107170941998061348069864865761133933014054341248744125788348424797393056511349501603957679287042853235547700125407539667561908066272735595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (298900501899466754505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (389860987585660726156171170824071692763762930945598029078949910172670543473058944381449594968516579886322507236724670943351424942080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (298891273199378975686656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1876780411667057880035348238446792295756609038983181723523090137609156403250450642884424174158047093560463419966062840927403 : Int) * 298900501899466754505625 * (389860987585660726156171170824071692763762930945598029078949910172670543473058944381449594968516579886322507236724670943351424942080000000000000000000000 : Int) = (1876780411667057880035348238446792295756609038983181723523090137609156403250450642884424174158047093560463419966062840927403 : Int) * 389873025107170941998061348069864865761133933014054341248744125788348424797393056511349501603957679287042853235547700125407539667561908066272735595703125 * (298891273199378975686656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G007082P06LogY) * q11EdgeS000G007082P06LogP6) / ((1 : Rat) - (q11EdgeS000G007082P06LogY ^ 2))) = N3.frac (1876780411667057880035348238446792295756609038983181723523090137609156403250450642884424174158047093560463419966062840927403) (389860987585660726156171170824071692763762930945598029078949910172670543473058944381449594968516579886322507236724670943351424942080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (389860987585660726156171170824071692763762930945598029078949910172670543473058944381449594968516579886322507236724670943351424942080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (194930493792830363078085585412035846381881465472799014539474955086335271736529472190724797484258289943161253618362335471675712471040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1876780411667057880035348238446792295756609038983181723523090137609156403250450642884424174158047093560463419966062840927403 : Int) * (194930493792830363078085585412035846381881465472799014539474955086335271736529472190724797484258289943161253618362335471675712471040000000000000000000000 : Int) = (1876780411667057880035348238446792295756609038983181723523090137609156403250450642884424174158047093560463419966062840927403 : Int) * 1 * 389860987585660726156171170824071692763762930945598029078949910172670543473058944381449594968516579886322507236724670943351424942080000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G007082P06LogY) * q11EdgeS000G007082P06LogP6) / ((1 : Rat) - (q11EdgeS000G007082P06LogY ^ 2)))) = N3.frac (1876780411667057880035348238446792295756609038983181723523090137609156403250450642884424174158047093560463419966062840927403) (194930493792830363078085585412035846381881465472799014539474955086335271736529472190724797484258289943161253618362335471675712471040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G007082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G007082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G007082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G007082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1087360117525 : Int) * 274877906944 - (271840029381 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G007082P06LogUp - q11EdgeS000G007082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087360117524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (271840029381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1087360117524 : Int) = (1 : Int) * 1099511627776 * (271840029381 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G007082P06LogUp - q11EdgeS000G007082P06LogDown) / q11EdgeS000G007082P06LogDown) = N3.frac (1) (1087360117524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (129131363916518006943497391095407179238859794274826976497743576919522796675131124521961579086781297027999834295629270076751708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (194930493792830363078085585412035846381881465472799014539474955086335271736529472190724797484258289943161253618362335471675712471040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (428847086344226798771788287906478862040139224040157831986844901189937597820364838819594554465368237874954757960397138037686567436288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1435070205184531011254024662877149544409019481756858998616696022515399622940658018732066776121785481303677790685152574264537549016 : Int) * 194930493792830363078085585412035846381881465472799014539474955086335271736529472190724797484258289943161253618362335471675712471040000000000000000000000 - (1876780411667057880035348238446792295756609038983181723523090137609156403250450642884424174158047093560463419966062840927403 : Int) * 129131363916518006943497391095407179238859794274826976497743576919522796675131124521961579086781297027999834295629270076751708984375) * (428847086344226798771788287906478862040139224040157831986844901189937597820364838819594554465368237874954757960397138037686567436288000000000000000000000 : Int) = (-4765888452867761126775820043589775771362994575885178848710531282360378761477406472307625077477001992761836559863538385461960403587143288081034181786181 : Int) * 129131363916518006943497391095407179238859794274826976497743576919522796675131124521961579086781297027999834295629270076751708984375 * 194930493792830363078085585412035846381881465472799014539474955086335271736529472190724797484258289943161253618362335471675712471040000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P06LogY) * q11EdgeS000G007082P06LogP6) / ((1 : Rat) - (q11EdgeS000G007082P06LogY ^ 2))))) = N3.frac (-4765888452867761126775820043589775771362994575885178848710531282360378761477406472307625077477001992761836559863538385461960403587143288081034181786181) (428847086344226798771788287906478862040139224040157831986844901189937597820364838819594554465368237874954757960397138037686567436288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G007082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (428847086344226798771788287906478862040139224040157831986844901189937597820364838819594554465368237874954757960397138037686567436288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (85769417268845359754357657581295772408027844808031566397368980237987519564072967763918910893073647574990951592079427607537313487257600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4765888452867761126775820043589775771362994575885178848710531282360378761477406472307625077477001992761836559863538385461960403587143288081034181786181 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 428847086344226798771788287906478862040139224040157831986844901189937597820364838819594554465368237874954757960397138037686567436288000000000000000000000) * (85769417268845359754357657581295772408027844808031566397368980237987519564072967763918910893073647574990951592079427607537313487257600000000000000000000 : Int) = (58497652067596093635582737097141307924715708187794848565361854228042655922814205565018952710042921118886224703140778005288427365893875757947177282427583 : Int) * 428847086344226798771788287906478862040139224040157831986844901189937597820364838819594554465368237874954757960397138037686567436288000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P06LogY) * q11EdgeS000G007082P06LogP6) / ((1 : Rat) - (q11EdgeS000G007082P06LogY ^ 2))))) + ((q11EdgeS000G007082P06LogK : Rat) * L2.lo)) = N3.frac (58497652067596093635582737097141307924715708187794848565361854228042655922814205565018952710042921118886224703140778005288427365893875757947177282427583) (85769417268845359754357657581295772408027844808031566397368980237987519564072967763918910893073647574990951592079427607537313487257600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (129131363916518006943497391095407179238859794274826976497743576919522796675131124521961579086781297027999834295629270076751708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (194930493792830363078085585412035846381881465472799014539474955086335271736529472190724797484258289943161253618362335471675712471040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (714745143907044664619647146510798103400232040066929719978074835316562663033941398032657590775613729791591263267328563396144279060480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1435070205184531011254024662877149544409019481756858998616696022515399622940658018732066776121785481303677790685152574264537549016 : Int) * 194930493792830363078085585412035846381881465472799014539474955086335271736529472190724797484258289943161253618362335471675712471040000000000000000000000 + (1876780411667057880035348238446792295756609038983181723523090137609156403250450642884424174158047093560463419966062840927403 : Int) * 129131363916518006943497391095407179238859794274826976497743576919522796675131124521961579086781297027999834295629270076751708984375) * (714745143907044664619647146510798103400232040066929719978074835316562663033941398032657590775613729791591263267328563396144279060480000000000000000000000 : Int) = (-7943147421446268544626366725553236600046566506216077665907741968385498316585678148010047453327856364099756218620120031944255319868507067050596136176013 : Int) * 129131363916518006943497391095407179238859794274826976497743576919522796675131124521961579086781297027999834295629270076751708984375 * 194930493792830363078085585412035846381881465472799014539474955086335271736529472190724797484258289943161253618362335471675712471040000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P06LogY) * q11EdgeS000G007082P06LogP6) / ((1 : Rat) - (q11EdgeS000G007082P06LogY ^ 2))))) = N3.frac (-7943147421446268544626366725553236600046566506216077665907741968385498316585678148010047453327856364099756218620120031944255319868507067050596136176013) (714745143907044664619647146510798103400232040066929719978074835316562663033941398032657590775613729791591263267328563396144279060480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (714745143907044664619647146510798103400232040066929719978074835316562663033941398032657590775613729791591263267328563396144279060480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087360117524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2144235431721133993858941439532394310200696120200789159934224505949687989101824194097972772326841189374773789801985690188432837181440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7943147421446268544626366725553236600046566506216077665907741968385498316585678148010047453327856364099756218620120031944255319868507067050596136176013 : Int) * 1087360117524 + (1 : Int) * 714745143907044664619647146510798103400232040066929719978074835316562663033941398032657590775613729791591263267328563396144279060480000000000000000000000) * (2144235431721133993858941439532394310200696120200789159934224505949687989101824194097972772326841189374773789801985690188432837181440000000000000000000000 : Int) = (-23829442262366841243090409282375541925949137916392186815537732926964959729620462583954957590797689568934848330030239972834910277045521201151788408528039 : Int) * 714745143907044664619647146510798103400232040066929719978074835316562663033941398032657590775613729791591263267328563396144279060480000000000000000000000 * 1087360117524 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P06LogY) * q11EdgeS000G007082P06LogP6) / ((1 : Rat) - (q11EdgeS000G007082P06LogY ^ 2))))) + ((q11EdgeS000G007082P06LogUp - q11EdgeS000G007082P06LogDown) / q11EdgeS000G007082P06LogDown)) = N3.frac (-23829442262366841243090409282375541925949137916392186815537732926964959729620462583954957590797689568934848330030239972834910277045521201151788408528039) (2144235431721133993858941439532394310200696120200789159934224505949687989101824194097972772326841189374773789801985690188432837181440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G007082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2144235431721133993858941439532394310200696120200789159934224505949687989101824194097972772326841189374773789801985690188432837181440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2144235431721133993858941439532394310200696120200789159934224505949687989101824194097972772326841189374773789801985690188432837181440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-23829442262366841243090409282375541925949137916392186815537732926964959729620462583954957590797689568934848330030239972834910277045521201151788408528039 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2144235431721133993858941439532394310200696120200789159934224505949687989101824194097972772326841189374773789801985690188432837181440000000000000000000000) * (2144235431721133993858941439532394310200696120200789159934224505949687989101824194097972772326841189374773789801985690188432837181440000000000000000000000 : Int) = (1462441301691874305282501353795827169042617481097437315872261975306104121308055933409006673536762172561127924820133743276060349678039074878121247398273881 : Int) * 2144235431721133993858941439532394310200696120200789159934224505949687989101824194097972772326841189374773789801985690188432837181440000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P06LogY) * q11EdgeS000G007082P06LogP6) / ((1 : Rat) - (q11EdgeS000G007082P06LogY ^ 2))))) + ((q11EdgeS000G007082P06LogUp - q11EdgeS000G007082P06LogDown) / q11EdgeS000G007082P06LogDown)) + ((q11EdgeS000G007082P06LogK : Rat) * L2.hi)) = N3.frac (1462441301691874305282501353795827169042617481097437315872261975306104121308055933409006673536762172561127924820133743276060349678039074878121247398273881) (2144235431721133993858941439532394310200696120200789159934224505949687989101824194097972772326841189374773789801985690188432837181440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (85769417268845359754357657581295772408027844808031566397368980237987519564072967763918910893073647574990951592079427607537313487257600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749904228033 : Int) * 85769417268845359754357657581295772408027844808031566397368980237987519564072967763918910893073647574990951592079427607537313487257600000000000000000000 ≤ (58497652067596093635582737097141307924715708187794848565361854228042655922814205565018952710042921118886224703140778005288427365893875757947177282427583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82934168712743303719544365105234318863286164533662625104345039871111003325361434429550450913468108875223727026959946544489569677705862026399865171345408 rfl
  have hInt115 : (58497652067596093635582737097141307924715708187794848565361854228042655922814205565018952710042921118886224703140778005288427365893875757947177282427583 : Int) * 1099511627776 < ((749904228033 : Int)+1) * 85769417268845359754357657581295772408027844808031566397368980237987519564072967763918910893073647574990951592079427607537313487257600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2835248556102056034813292476061453544741680274368941293023940366876516238711533334368459979605538699767224565119481063047743809551737973600134828654591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P06LogY) * q11EdgeS000G007082P06LogP6) / ((1 : Rat) - (q11EdgeS000G007082P06LogY ^ 2))))) + ((q11EdgeS000G007082P06LogK : Rat) * L2.lo))) = N3.frac (749904228033) 1099511627776 := root129_rdn_cert (749904228033 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2144235431721133993858941439532394310200696120200789159934224505949687989101824194097972772326841189374773789801985690188432837181440000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749904228035 : Int)-1) * 2144235431721133993858941439532394310200696120200789159934224505949687989101824194097972772326841189374773789801985690188432837181440000000000000000000000 < (1462441301691874305282501353795827169042617481097437315872261975306104121308055933409006673536762172561127924820133743276060349678039074878121247398273881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097316565687442140020761863667306528564545978765055405277846777797468388367537603541719273463825526719543366413795244108325146487281535567719870974918655 rfl
  have hInt119 : (1462441301691874305282501353795827169042617481097437315872261975306104121308055933409006673536762172561127924820133743276060349678039074878121247398273881 : Int) * 1099511627776 ≤ (749904228035 : Int) * 2144235431721133993858941439532394310200696120200789159934224505949687989101824194097972772326841189374773789801985690188432837181440000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46918866033691853838179575865087781636150141435733754656377728152219600734286590556253498863015662655230423388190446080107690694158464432280129025081344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P06LogY) * q11EdgeS000G007082P06LogP6) / ((1 : Rat) - (q11EdgeS000G007082P06LogY ^ 2))))) + ((q11EdgeS000G007082P06LogUp - q11EdgeS000G007082P06LogDown) / q11EdgeS000G007082P06LogDown)) + ((q11EdgeS000G007082P06LogK : Rat) * L2.hi))) = N3.frac (749904228035) 1099511627776 := root129_rup_cert (749904228035 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G007082P06LogPositive.lo = N3.frac (749904228033) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G007082P06LogPositive.hi = N3.frac (749904228035) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749904228033 : Int) * 1099511627776 = (749904228033 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P06LogY) * q11EdgeS000G007082P06LogP6) / ((1 : Rat) - (q11EdgeS000G007082P06LogY ^ 2))))) + ((q11EdgeS000G007082P06LogK : Rat) * L2.lo))) = q11EdgeS000G007082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749904228035 : Int) * 1099511627776 = (749904228035 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G007082P06LogY * q11EdgeS000G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P06LogY) * q11EdgeS000G007082P06LogP6) / ((1 : Rat) - (q11EdgeS000G007082P06LogY ^ 2))))) + ((q11EdgeS000G007082P06LogUp - q11EdgeS000G007082P06LogDown) / q11EdgeS000G007082P06LogDown)) + ((q11EdgeS000G007082P06LogK : Rat) * L2.hi))) = q11EdgeS000G007082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G007082P06LogValue : QI := ⟨((749904228033 : Rat) / 1099511627776), ((749904228035 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082P06LogValue_exact : logI q11EdgeS000G007082P06LogArgument = q11EdgeS000G007082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G007082P06LogArgument q11EdgeS000G007082P06LogK q11EdgeS000G007082P06LogPositive q11EdgeS000G007082P06LogValue q11EdgeS000G007082P06LogK_exact q11EdgeS000G007082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P06LogArgument = N3.frac (49450685888333429429506332844374208301730561) (25001654585010863733774739594080414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001654585010863733774739594080414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001654585010863733774739594080414024999999 rfl
  have hInt7 : (0 : Int) * 25001654585010863733774739594080414025000000 < (49450685888333429429506332844374208301730561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49450685888333429429506332844374208301730560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G007082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P06LogPositive.lo = N3.frac (749904228033) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G007082P06LogPositive.hi = N3.frac (749904228035) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G007082P06LogValue.lo = N3.frac (749904228033) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G007082P06LogValue.hi = N3.frac (749904228035) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749904228033 : Int) * 1099511627776 = (749904228033 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G007082P06LogPositive.lo = q11EdgeS000G007082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749904228035 : Int) * 1099511627776 = (749904228035 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G007082P06LogPositive.hi = q11EdgeS000G007082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G007082P06AtanMagnitude : Rat := ((2343936564260264359723 : Rat) / 21955340650000000000)
def q11EdgeS000G007082P06AtanReduced : Rat := ((21955340650000000000 : Rat) / 2343936564260264359723)
def q11EdgeS000G007082P06AtanRatio : Rat := ((21955340650000000000 : Rat) / 2343936564260264359723)
def q11EdgeS000G007082P06AtanDown : Rat := ((10298978523 : Rat) / 1099511627776)
def q11EdgeS000G007082P06AtanUp : Rat := ((2574744631 : Rat) / 274877906944)
def q11EdgeS000G007082P06AtanIndex : Nat := 0
theorem q11EdgeS000G007082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G007082P06AtanArgument = q11EdgeS000G007082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G007082P06AtanArgument = N3.frac (2343936564260264359723) (21955340650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21955340650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955340649999999999 rfl
  have hInt5 : (0 : Int) * 21955340650000000000 ≤ (2343936564260264359723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2343936564260264359723 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G007082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G007082P06AtanMagnitude = N3.frac (2343936564260264359723) (21955340650000000000) := rfl
  have hInt8 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2343936564260264359723 : Int) * 21955340650000000000 = (2343936564260264359723 : Int) * 21955340650000000000 := rfl
  have hBridge11 : q11EdgeS000G007082P06AtanArgument = q11EdgeS000G007082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G007082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G007082P06AtanMagnitude = q11EdgeS000G007082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G007082P06AtanMagnitude = N3.frac (2343936564260264359723) (21955340650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21955340650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955340649999999999 rfl
  have hInt5 : (1 : Int) * 21955340650000000000 < (2343936564260264359723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2321981223610264359722 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G007082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2343936564260264359723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2343936564260264359723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21955340650000000000 * (2343936564260264359723 : Int) = (21955340650000000000 : Int) * 1 * (2343936564260264359723 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G007082P06AtanMagnitude) = N3.frac (21955340650000000000) (2343936564260264359723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G007082P06AtanReduced = N3.frac (21955340650000000000) (2343936564260264359723) := rfl
  have hInt14 : (2343936564260264359723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2343936564260264359723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21955340650000000000 : Int) * 2343936564260264359723 = (21955340650000000000 : Int) * 2343936564260264359723 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G007082P06AtanMagnitude) = q11EdgeS000G007082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G007082P06AtanIndex_exact : atIdx q11EdgeS000G007082P06AtanReduced = q11EdgeS000G007082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G007082P06AtanReduced = N3.frac (21955340650000000000) (2343936564260264359723) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2343936564260264359723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2343936564260264359722 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21955340650000000000 : Int) * 8 < (1 : Int) * 2343936564260264359723 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2168293839060264359722 rfl
  have hBridge13 : q11EdgeS000G007082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G007082P06AtanIndex]
theorem q11EdgeS000G007082P06AtanRatio_exact : (q11EdgeS000G007082P06AtanReduced - (q11EdgeS000G007082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G007082P06AtanReduced * ((q11EdgeS000G007082P06AtanIndex : Rat) / 4)) = q11EdgeS000G007082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G007082P06AtanReduced = N3.frac (21955340650000000000) (2343936564260264359723) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G007082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G007082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G007082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G007082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2343936564260264359723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2343936564260264359723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21955340650000000000 : Int) * 1 - (0 : Int) * 2343936564260264359723) * (2343936564260264359723 : Int) = (21955340650000000000 : Int) * 2343936564260264359723 * 1 := rfl
  have hBridge16 : (q11EdgeS000G007082P06AtanReduced - ((q11EdgeS000G007082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (21955340650000000000) (2343936564260264359723) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2343936564260264359723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21955340650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2343936564260264359723 * 1 := rfl
  have hBridge22 : (q11EdgeS000G007082P06AtanReduced * ((q11EdgeS000G007082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G007082P06AtanReduced * ((q11EdgeS000G007082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2343936564260264359723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2343936564260264359723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21955340650000000000 : Int) * 1 * (2343936564260264359723 : Int) = (21955340650000000000 : Int) * 2343936564260264359723 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P06AtanReduced - ((q11EdgeS000G007082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P06AtanReduced * ((q11EdgeS000G007082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21955340650000000000) (2343936564260264359723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G007082P06AtanRatio = N3.frac (21955340650000000000) (2343936564260264359723) := rfl
  have hInt35 : (2343936564260264359723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2343936564260264359723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21955340650000000000 : Int) * 2343936564260264359723 = (21955340650000000000 : Int) * 2343936564260264359723 := rfl
  have hBridge38 : ((q11EdgeS000G007082P06AtanReduced - ((q11EdgeS000G007082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P06AtanReduced * ((q11EdgeS000G007082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G007082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G007082P06AtanDown_exact : rdn q11EdgeS000G007082P06AtanRatio = q11EdgeS000G007082P06AtanDown := by
  have hBridge1 : q11EdgeS000G007082P06AtanRatio = N3.frac (21955340650000000000) (2343936564260264359723) := rfl
  have hInt2 : 0 < (2343936564260264359723 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10298978523 : Int) * 2343936564260264359723 ≤ (21955340650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1867209871310476770871 rfl
  have hInt4 : (21955340650000000000 : Int) * 1099511627776 < ((10298978523 : Int)+1) * 2343936564260264359723 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 476726692949787588851 rfl
  have hBridge5 : (rdn q11EdgeS000G007082P06AtanRatio) = N3.frac (10298978523) 1099511627776 := root129_rdn_cert (10298978523 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P06AtanDown = N3.frac (10298978523) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10298978523 : Int) * 1099511627776 = (10298978523 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G007082P06AtanRatio) = q11EdgeS000G007082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G007082P06AtanUp_exact : rup q11EdgeS000G007082P06AtanRatio = q11EdgeS000G007082P06AtanUp := by
  have hBridge1 : q11EdgeS000G007082P06AtanRatio = N3.frac (21955340650000000000) (2343936564260264359723) := rfl
  have hInt2 : 0 < (2343936564260264359723 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10298978524 : Int)-1) * 2343936564260264359723 < (21955340650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1867209871310476770870 rfl
  have hInt4 : (21955340650000000000 : Int) * 1099511627776 ≤ (10298978524 : Int) * 2343936564260264359723 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 476726692949787588852 rfl
  have hBridge5 : (rup q11EdgeS000G007082P06AtanRatio) = N3.frac (10298978524) 1099511627776 := root129_rup_cert (10298978524 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P06AtanUp = N3.frac (2574744631) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10298978524 : Int) * 274877906944 = (2574744631 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G007082P06AtanRatio) = q11EdgeS000G007082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G007082P06AtanH0 : Rat := ((994137129147513316790148677951410609107147892421031026251087996008053440344727998911196083040795344961950470761871955128117 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G007082P06AtanH1 : Rat := ((822311720380314649529337164736997929925435119658849795603822132718048603343629974387625809195734601 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G007082P06AtanH2 : Rat := ((136038698472103749020894104856379057238997301071322193603845448935627841157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G007082P06AtanH3 : Rat := ((16075421014759815196325189313296881280334884815511 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G007082P06AtanH4 : Rat := ((13297229395133365984414175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G007082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P06AtanP1 : Rat := ((106068958617215261529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G007082P06AtanP2 : Rat := ((11250623982140523685111712628311867417841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G007082P06AtanP3 : Rat := ((1193341969579512780355422223615725629509146697755106735538889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G007082P06AtanP4 : Rat := ((126576539987515494607533447796432871258128056114621249569936445678606812885101281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G007082P06AtanP5 : Rat := ((13425841781846073753705994157043576966588175329521299928299449073442529629853672495374152180067918649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G007082P06AtanP6 : Rat := ((1424065056359910806075843214907168486053405827205992053049592164815507998814152387899062177106703880855463651925231354321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G007082P06AtanH6_exact : hsum (-q11EdgeS000G007082P06AtanDown ^ 2) 6 0 = q11EdgeS000G007082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G007082P06AtanDown = N3.frac (10298978523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10298978523 : Int) * (10298978523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106068958617215261529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P06AtanDown ^ 2) = (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) := pow_two q11EdgeS000G007082P06AtanDown
  have hBridge8 : (q11EdgeS000G007082P06AtanDown ^ 2) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P06AtanDown ^ 2)) = N3.frac (-106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G007082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G007082P06AtanH5_exact : hsum (-q11EdgeS000G007082P06AtanDown ^ 2) 5 1 = q11EdgeS000G007082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G007082P06AtanDown = N3.frac (10298978523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10298978523 : Int) * (10298978523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106068958617215261529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P06AtanDown ^ 2) = (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) := pow_two q11EdgeS000G007082P06AtanDown
  have hBridge8 : (q11EdgeS000G007082P06AtanDown ^ 2) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P06AtanDown ^ 2)) = N3.frac (-106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-106068958617215261529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH6)) = q11EdgeS000G007082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P06AtanDown ^ 2) 5 0 q11EdgeS000G007082P06AtanH6 q11EdgeS000G007082P06AtanH5 q11EdgeS000G007082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_041be5a3fa5fd596 : q11EdgeS000G007082P06AtanH4 = N3.frac (13297229395133365984414175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P06AtanH4_exact : hsum (-q11EdgeS000G007082P06AtanDown ^ 2) 4 2 = q11EdgeS000G007082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G007082P06AtanDown = N3.frac (10298978523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10298978523 : Int) * (10298978523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106068958617215261529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P06AtanDown ^ 2) = (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) := pow_two q11EdgeS000G007082P06AtanDown
  have hBridge8 : (q11EdgeS000G007082P06AtanDown ^ 2) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P06AtanDown ^ 2)) = N3.frac (-106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P06AtanH4 = N3.frac (13297229395133365984414175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_041be5a3fa5fd596
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-106068958617215261529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-106068958617215261529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH5) = N3.frac (-106068958617215261529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-106068958617215261529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297229395133365984414175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH5)) = N3.frac (13297229395133365984414175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297229395133365984414175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297229395133365984414175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH5)) = q11EdgeS000G007082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P06AtanDown ^ 2) 4 1 q11EdgeS000G007082P06AtanH5 q11EdgeS000G007082P06AtanH4 q11EdgeS000G007082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_549267f3388b95b7 : q11EdgeS000G007082P06AtanH3 = N3.frac (16075421014759815196325189313296881280334884815511) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P06AtanH3_exact : hsum (-q11EdgeS000G007082P06AtanDown ^ 2) 3 3 = q11EdgeS000G007082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G007082P06AtanDown = N3.frac (10298978523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10298978523 : Int) * (10298978523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106068958617215261529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P06AtanDown ^ 2) = (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) := pow_two q11EdgeS000G007082P06AtanDown
  have hBridge8 : (q11EdgeS000G007082P06AtanDown ^ 2) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P06AtanDown ^ 2)) = N3.frac (-106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P06AtanH3 = N3.frac (16075421014759815196325189313296881280334884815511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_549267f3388b95b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P06AtanH4 = N3.frac (13297229395133365984414175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_041be5a3fa5fd596
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-106068958617215261529 : Int) * (13297229395133365984414175 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-156713697159557702191978083175990840053308175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH4) = N3.frac (-156713697159557702191978083175990840053308175) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-156713697159557702191978083175990840053308175 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075421014759815196325189313296881280334884815511 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH4)) = N3.frac (16075421014759815196325189313296881280334884815511) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075421014759815196325189313296881280334884815511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075421014759815196325189313296881280334884815511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH4)) = q11EdgeS000G007082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P06AtanDown ^ 2) 3 2 q11EdgeS000G007082P06AtanH4 q11EdgeS000G007082P06AtanH3 q11EdgeS000G007082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_460ded9c6800c1eb : q11EdgeS000G007082P06AtanH2 = N3.frac (136038698472103749020894104856379057238997301071322193603845448935627841157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P06AtanH2_exact : hsum (-q11EdgeS000G007082P06AtanDown ^ 2) 2 4 = q11EdgeS000G007082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G007082P06AtanDown = N3.frac (10298978523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10298978523 : Int) * (10298978523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106068958617215261529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P06AtanDown ^ 2) = (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) := pow_two q11EdgeS000G007082P06AtanDown
  have hBridge8 : (q11EdgeS000G007082P06AtanDown ^ 2) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P06AtanDown ^ 2)) = N3.frac (-106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P06AtanH2 = N3.frac (136038698472103749020894104856379057238997301071322193603845448935627841157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_460ded9c6800c1eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P06AtanH3 = N3.frac (16075421014759815196325189313296881280334884815511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_549267f3388b95b7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-106068958617215261529 : Int) * (16075421014759815196325189313296881280334884815511 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-1705103166368871403960540165133695943791797620093234303645712780776319 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH3) = N3.frac (-1705103166368871403960540165133695943791797620093234303645712780776319) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-1705103166368871403960540165133695943791797620093234303645712780776319 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136038698472103749020894104856379057238997301071322193603845448935627841157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH3)) = N3.frac (136038698472103749020894104856379057238997301071322193603845448935627841157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136038698472103749020894104856379057238997301071322193603845448935627841157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136038698472103749020894104856379057238997301071322193603845448935627841157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH3)) = q11EdgeS000G007082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P06AtanDown ^ 2) 2 3 q11EdgeS000G007082P06AtanH3 q11EdgeS000G007082P06AtanH2 q11EdgeS000G007082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e40f8c0f80645945 : q11EdgeS000G007082P06AtanH1 = N3.frac (822311720380314649529337164736997929925435119658849795603822132718048603343629974387625809195734601) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P06AtanH1_exact : hsum (-q11EdgeS000G007082P06AtanDown ^ 2) 1 5 = q11EdgeS000G007082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G007082P06AtanDown = N3.frac (10298978523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10298978523 : Int) * (10298978523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106068958617215261529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P06AtanDown ^ 2) = (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) := pow_two q11EdgeS000G007082P06AtanDown
  have hBridge8 : (q11EdgeS000G007082P06AtanDown ^ 2) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P06AtanDown ^ 2)) = N3.frac (-106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P06AtanH1 = N3.frac (822311720380314649529337164736997929925435119658849795603822132718048603343629974387625809195734601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e40f8c0f80645945
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P06AtanH2 = N3.frac (136038698472103749020894104856379057238997301071322193603845448935627841157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_460ded9c6800c1eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-106068958617215261529 : Int) * (136038698472103749020894104856379057238997301071322193603845448935627841157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-14429483078577397582064046093211398868707149487173608596295431168663693972212457071531424949053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH2) = N3.frac (-14429483078577397582064046093211398868707149487173608596295431168663693972212457071531424949053) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-14429483078577397582064046093211398868707149487173608596295431168663693972212457071531424949053 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822311720380314649529337164736997929925435119658849795603822132718048603343629974387625809195734601 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH2)) = N3.frac (822311720380314649529337164736997929925435119658849795603822132718048603343629974387625809195734601) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822311720380314649529337164736997929925435119658849795603822132718048603343629974387625809195734601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822311720380314649529337164736997929925435119658849795603822132718048603343629974387625809195734601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH2)) = q11EdgeS000G007082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P06AtanDown ^ 2) 1 4 q11EdgeS000G007082P06AtanH2 q11EdgeS000G007082P06AtanH1 q11EdgeS000G007082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_07d5bf0d7bcaaa23 : q11EdgeS000G007082P06AtanH0 = N3.frac (994137129147513316790148677951410609107147892421031026251087996008053440344727998911196083040795344961950470761871955128117) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P06AtanH0_exact : hsum (-q11EdgeS000G007082P06AtanDown ^ 2) 0 6 = q11EdgeS000G007082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G007082P06AtanDown = N3.frac (10298978523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10298978523 : Int) * (10298978523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106068958617215261529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P06AtanDown ^ 2) = (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) := pow_two q11EdgeS000G007082P06AtanDown
  have hBridge8 : (q11EdgeS000G007082P06AtanDown ^ 2) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P06AtanDown ^ 2)) = N3.frac (-106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P06AtanH0 = N3.frac (994137129147513316790148677951410609107147892421031026251087996008053440344727998911196083040795344961950470761871955128117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_07d5bf0d7bcaaa23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P06AtanH1 = N3.frac (822311720380314649529337164736997929925435119658849795603822132718048603343629974387625809195734601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e40f8c0f80645945
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-106068958617215261529 : Int) * (822311720380314649529337164736997929925435119658849795603822132718048603343629974387625809195734601 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-29073915946490227380203269748962509788837818220026188715856260095894131755861021217377972057720140872250447635829821643 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH1) = N3.frac (-29073915946490227380203269748962509788837818220026188715856260095894131755861021217377972057720140872250447635829821643) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-29073915946490227380203269748962509788837818220026188715856260095894131755861021217377972057720140872250447635829821643 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994137129147513316790148677951410609107147892421031026251087996008053440344727998911196083040795344961950470761871955128117 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH1)) = N3.frac (994137129147513316790148677951410609107147892421031026251087996008053440344727998911196083040795344961950470761871955128117) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994137129147513316790148677951410609107147892421031026251087996008053440344727998911196083040795344961950470761871955128117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994137129147513316790148677951410609107147892421031026251087996008053440344727998911196083040795344961950470761871955128117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P06AtanDown ^ 2)) * q11EdgeS000G007082P06AtanH1)) = q11EdgeS000G007082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P06AtanDown ^ 2) 0 5 q11EdgeS000G007082P06AtanH1 q11EdgeS000G007082P06AtanH0 q11EdgeS000G007082P06AtanH1_exact hBridge33
theorem q11EdgeS000G007082P06AtanP0_exact : (q11EdgeS000G007082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G007082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_61e3d2813d34a3b9 : q11EdgeS000G007082P06AtanP1 = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P06AtanP1_exact : (q11EdgeS000G007082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G007082P06AtanP1 = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61e3d2813d34a3b9
  have hBridge2 : q11EdgeS000G007082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P06AtanDown = N3.frac (10298978523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10298978523 : Int) * (10298978523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106068958617215261529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P06AtanDown ^ 2) = (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) := pow_two q11EdgeS000G007082P06AtanDown
  have hBridge10 : (q11EdgeS000G007082P06AtanDown ^ 2) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (106068958617215261529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106068958617215261529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P06AtanP0 * (q11EdgeS000G007082P06AtanDown ^ 2)) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106068958617215261529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (106068958617215261529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P06AtanP0 * (q11EdgeS000G007082P06AtanDown ^ 2)) = q11EdgeS000G007082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P06AtanDown ^ 2) 0 q11EdgeS000G007082P06AtanP0 q11EdgeS000G007082P06AtanP1 q11EdgeS000G007082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ed42e631caf99f70 : q11EdgeS000G007082P06AtanP2 = N3.frac (11250623982140523685111712628311867417841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P06AtanP2_exact : (q11EdgeS000G007082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G007082P06AtanP2 = N3.frac (11250623982140523685111712628311867417841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed42e631caf99f70
  have hBridge2 : q11EdgeS000G007082P06AtanP1 = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61e3d2813d34a3b9
  have hBridge3 : q11EdgeS000G007082P06AtanDown = N3.frac (10298978523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10298978523 : Int) * (10298978523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106068958617215261529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P06AtanDown ^ 2) = (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) := pow_two q11EdgeS000G007082P06AtanDown
  have hBridge10 : (q11EdgeS000G007082P06AtanDown ^ 2) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106068958617215261529 : Int) * (106068958617215261529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11250623982140523685111712628311867417841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P06AtanP1 * (q11EdgeS000G007082P06AtanDown ^ 2)) = N3.frac (11250623982140523685111712628311867417841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11250623982140523685111712628311867417841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11250623982140523685111712628311867417841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P06AtanP1 * (q11EdgeS000G007082P06AtanDown ^ 2)) = q11EdgeS000G007082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P06AtanDown ^ 2) 1 q11EdgeS000G007082P06AtanP1 q11EdgeS000G007082P06AtanP2 q11EdgeS000G007082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_408b045d54ab45e5 : q11EdgeS000G007082P06AtanP3 = N3.frac (1193341969579512780355422223615725629509146697755106735538889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P06AtanP3_exact : (q11EdgeS000G007082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G007082P06AtanP3 = N3.frac (1193341969579512780355422223615725629509146697755106735538889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_408b045d54ab45e5
  have hBridge2 : q11EdgeS000G007082P06AtanP2 = N3.frac (11250623982140523685111712628311867417841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed42e631caf99f70
  have hBridge3 : q11EdgeS000G007082P06AtanDown = N3.frac (10298978523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10298978523 : Int) * (10298978523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106068958617215261529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P06AtanDown ^ 2) = (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) := pow_two q11EdgeS000G007082P06AtanDown
  have hBridge10 : (q11EdgeS000G007082P06AtanDown ^ 2) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11250623982140523685111712628311867417841 : Int) * (106068958617215261529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1193341969579512780355422223615725629509146697755106735538889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P06AtanP2 * (q11EdgeS000G007082P06AtanDown ^ 2)) = N3.frac (1193341969579512780355422223615725629509146697755106735538889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1193341969579512780355422223615725629509146697755106735538889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1193341969579512780355422223615725629509146697755106735538889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P06AtanP2 * (q11EdgeS000G007082P06AtanDown ^ 2)) = q11EdgeS000G007082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P06AtanDown ^ 2) 2 q11EdgeS000G007082P06AtanP2 q11EdgeS000G007082P06AtanP3 q11EdgeS000G007082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_09df3d31c891a956 : q11EdgeS000G007082P06AtanP4 = N3.frac (126576539987515494607533447796432871258128056114621249569936445678606812885101281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P06AtanP4_exact : (q11EdgeS000G007082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G007082P06AtanP4 = N3.frac (126576539987515494607533447796432871258128056114621249569936445678606812885101281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09df3d31c891a956
  have hBridge2 : q11EdgeS000G007082P06AtanP3 = N3.frac (1193341969579512780355422223615725629509146697755106735538889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_408b045d54ab45e5
  have hBridge3 : q11EdgeS000G007082P06AtanDown = N3.frac (10298978523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10298978523 : Int) * (10298978523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106068958617215261529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P06AtanDown ^ 2) = (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) := pow_two q11EdgeS000G007082P06AtanDown
  have hBridge10 : (q11EdgeS000G007082P06AtanDown ^ 2) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1193341969579512780355422223615725629509146697755106735538889 : Int) * (106068958617215261529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (126576539987515494607533447796432871258128056114621249569936445678606812885101281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P06AtanP3 * (q11EdgeS000G007082P06AtanDown ^ 2)) = N3.frac (126576539987515494607533447796432871258128056114621249569936445678606812885101281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126576539987515494607533447796432871258128056114621249569936445678606812885101281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (126576539987515494607533447796432871258128056114621249569936445678606812885101281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P06AtanP3 * (q11EdgeS000G007082P06AtanDown ^ 2)) = q11EdgeS000G007082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P06AtanDown ^ 2) 3 q11EdgeS000G007082P06AtanP3 q11EdgeS000G007082P06AtanP4 q11EdgeS000G007082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c9548c2085aa977d : q11EdgeS000G007082P06AtanP5 = N3.frac (13425841781846073753705994157043576966588175329521299928299449073442529629853672495374152180067918649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P06AtanP5_exact : (q11EdgeS000G007082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G007082P06AtanP5 = N3.frac (13425841781846073753705994157043576966588175329521299928299449073442529629853672495374152180067918649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9548c2085aa977d
  have hBridge2 : q11EdgeS000G007082P06AtanP4 = N3.frac (126576539987515494607533447796432871258128056114621249569936445678606812885101281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09df3d31c891a956
  have hBridge3 : q11EdgeS000G007082P06AtanDown = N3.frac (10298978523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10298978523 : Int) * (10298978523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106068958617215261529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P06AtanDown ^ 2) = (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) := pow_two q11EdgeS000G007082P06AtanDown
  have hBridge10 : (q11EdgeS000G007082P06AtanDown ^ 2) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126576539987515494607533447796432871258128056114621249569936445678606812885101281 : Int) * (106068958617215261529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13425841781846073753705994157043576966588175329521299928299449073442529629853672495374152180067918649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P06AtanP4 * (q11EdgeS000G007082P06AtanDown ^ 2)) = N3.frac (13425841781846073753705994157043576966588175329521299928299449073442529629853672495374152180067918649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13425841781846073753705994157043576966588175329521299928299449073442529629853672495374152180067918649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13425841781846073753705994157043576966588175329521299928299449073442529629853672495374152180067918649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P06AtanP4 * (q11EdgeS000G007082P06AtanDown ^ 2)) = q11EdgeS000G007082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P06AtanDown ^ 2) 4 q11EdgeS000G007082P06AtanP4 q11EdgeS000G007082P06AtanP5 q11EdgeS000G007082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_214e959f20e9eb3a : q11EdgeS000G007082P06AtanP6 = N3.frac (1424065056359910806075843214907168486053405827205992053049592164815507998814152387899062177106703880855463651925231354321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G007082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P06AtanP6_exact : (q11EdgeS000G007082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G007082P06AtanP6 = N3.frac (1424065056359910806075843214907168486053405827205992053049592164815507998814152387899062177106703880855463651925231354321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_214e959f20e9eb3a
  have hBridge2 : q11EdgeS000G007082P06AtanP5 = N3.frac (13425841781846073753705994157043576966588175329521299928299449073442529629853672495374152180067918649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9548c2085aa977d
  have hBridge3 : q11EdgeS000G007082P06AtanDown = N3.frac (10298978523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10298978523 : Int) * (10298978523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106068958617215261529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P06AtanDown ^ 2) = (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanDown) := pow_two q11EdgeS000G007082P06AtanDown
  have hBridge10 : (q11EdgeS000G007082P06AtanDown ^ 2) = N3.frac (106068958617215261529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13425841781846073753705994157043576966588175329521299928299449073442529629853672495374152180067918649 : Int) * (106068958617215261529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1424065056359910806075843214907168486053405827205992053049592164815507998814152387899062177106703880855463651925231354321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P06AtanP5 * (q11EdgeS000G007082P06AtanDown ^ 2)) = N3.frac (1424065056359910806075843214907168486053405827205992053049592164815507998814152387899062177106703880855463651925231354321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1424065056359910806075843214907168486053405827205992053049592164815507998814152387899062177106703880855463651925231354321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1424065056359910806075843214907168486053405827205992053049592164815507998814152387899062177106703880855463651925231354321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P06AtanP5 * (q11EdgeS000G007082P06AtanDown ^ 2)) = q11EdgeS000G007082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P06AtanDown ^ 2) 5 q11EdgeS000G007082P06AtanP5 q11EdgeS000G007082P06AtanP6 q11EdgeS000G007082P06AtanP5_exact hBridge19
def q11EdgeS000G007082P06AtanSeries : QI := ⟨((160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053 : Rat) / (5005 * 2 ^ 520)), ((160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G007082P06AtanShifted : QI := ⟨((160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053 : Rat) / (5005 * 2 ^ 520)), ((160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G007082P06AtanPositive : QI := ⟨((511628059665049247157428696501997750752380431840037501404845606573901240933614238821010615751555930576665306477875549210779030368207977655264643304031640325636124996461968673 : Rat) / (95462799072265625 * 2 ^ 520)), ((511628059665347258013679980779600690928658840130638041461210758566509520285308257624816927029056846466056219232202719647339881129569658744875609473591210022186395697469670111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G007082P06AtanValue : QI := ⟨((1716810148843 : Rat) / 1099511627776), ((1716810148845 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_401bf0274fbc2603 : q11EdgeS000G007082P06AtanSeries.lo = N3.frac (160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd2969d2076a4721 : q11EdgeS000G007082P06AtanSeries.hi = N3.frac (160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P06AtanSeries_exact : atser q11EdgeS000G007082P06AtanRatio = q11EdgeS000G007082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G007082P06AtanRatio q11EdgeS000G007082P06AtanDown q11EdgeS000G007082P06AtanUp q11EdgeS000G007082P06AtanH0 q11EdgeS000G007082P06AtanP6 q11EdgeS000G007082P06AtanSeries
    q11EdgeS000G007082P06AtanDown_exact q11EdgeS000G007082P06AtanUp_exact q11EdgeS000G007082P06AtanH0_exact q11EdgeS000G007082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P06AtanDown = N3.frac (10298978523) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G007082P06AtanUp = N3.frac (2574744631) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G007082P06AtanH0 = N3.frac (994137129147513316790148677951410609107147892421031026251087996008053440344727998911196083040795344961950470761871955128117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_07d5bf0d7bcaaa23
  have hBridge7 : q11EdgeS000G007082P06AtanP6 = N3.frac (1424065056359910806075843214907168486053405827205992053049592164815507998814152387899062177106703880855463651925231354321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_214e959f20e9eb3a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (10298978523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10298978523 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G007082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (10298978523 : Int) * (994137129147513316790148677951410609107147892421031026251087996008053440344727998911196083040795344961950470761871955128117 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (10238596942007116948478236532198421500748864349828913012876604476270052117146615377063175843478875790601504150566258713140496696431191 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanH0) = N3.frac (10238596942007116948478236532198421500748864349828913012876604476270052117146615377063175843478875790601504150566258713140496696431191) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10298978523 : Int) * (1424065056359910806075843214907168486053405827205992053049592164815507998814152387899062177106703880855463651925231354321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14666415430805505949970727179444201676606451645397561251266426359343993137121664911421606453863565548251171018385105319958182247883 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanP6) = N3.frac (14666415430805505949970727179444201676606451645397561251266426359343993137121664911421606453863565548251171018385105319958182247883) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14666415430805505949970727179444201676606451645397561251266426359343993137121664911421606453863565548251171018385105319958182247883 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14666415430805505949970727179444201676606451645397561251266426359343993137121664911421606453863565548251171018385105319958182247883 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanP6) / (13 : Rat)) = N3.frac (14666415430805505949970727179444201676606451645397561251266426359343993137121664911421606453863565548251171018385105319958182247883) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((10238596942007116948478236532198421500748864349828913012876604476270052117146615377063175843478875790601504150566258713140496696431191 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14666415430805505949970727179444201676606451645397561251266426359343993137121664911421606453863565548251171018385105319958182247883 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanH0) - ((q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanP6) / (13 : Rat))) = N3.frac (160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((10238596942007116948478236532198421500748864349828913012876604476270052117146615377063175843478875790601504150566258713140496696431191 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14666415430805505949970727179444201676606451645397561251266426359343993137121664911421606453863565548251171018385105319958182247883 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (160910154597657266741976984531982156077634175897529915267969415862714544386109388021229691084296827683512357414353256552424076739154799182274281058348112997963 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanH0) + ((q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanP6) / (13 : Rat))) = N3.frac (160910154597657266741976984531982156077634175897529915267969415862714544386109388021229691084296827683512357414353256552424076739154799182274281058348112997963) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2574744631 : Int) * 1099511627776 - (10298978523 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G007082P06AtanUp - q11EdgeS000G007082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((160910154597657266741976984531982156077634175897529915267969415862714544386109388021229691084296827683512357414353256552424076739154799182274281058348112997963 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanH0) + ((q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P06AtanUp - q11EdgeS000G007082P06AtanDown)) = N3.frac (160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G007082P06AtanSeries.lo = N3.frac (160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_401bf0274fbc2603
  have hBridge52 : q11EdgeS000G007082P06AtanSeries.hi = N3.frac (160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd2969d2076a4721
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanH0) - ((q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanP6) / (13 : Rat))) = q11EdgeS000G007082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanH0) + ((q11EdgeS000G007082P06AtanDown * q11EdgeS000G007082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P06AtanUp - q11EdgeS000G007082P06AtanDown)) = q11EdgeS000G007082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aa414437b86caf11 : q11EdgeS000G007082P06AtanShifted.lo = N3.frac (160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f3cba8a2d652ce1 : q11EdgeS000G007082P06AtanShifted.hi = N3.frac (160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P06AtanShifted_exact : atanS q11EdgeS000G007082P06AtanReduced = q11EdgeS000G007082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G007082P06AtanReduced q11EdgeS000G007082P06AtanRatio q11EdgeS000G007082P06AtanIndex q11EdgeS000G007082P06AtanSeries q11EdgeS000G007082P06AtanShifted
    q11EdgeS000G007082P06AtanIndex_exact q11EdgeS000G007082P06AtanRatio_exact q11EdgeS000G007082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P06AtanSeries.lo = N3.frac (160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_401bf0274fbc2603
  have hBridge5 : q11EdgeS000G007082P06AtanSeries.hi = N3.frac (160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd2969d2076a4721
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G007082P06AtanSeries.lo) = N3.frac (160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G007082P06AtanSeries.hi) = N3.frac (160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G007082P06AtanShifted.lo = N3.frac (160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa414437b86caf11
  have hBridge17 : q11EdgeS000G007082P06AtanShifted.hi = N3.frac (160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f3cba8a2d652ce1
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G007082P06AtanSeries.lo) = q11EdgeS000G007082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G007082P06AtanSeries.hi) = q11EdgeS000G007082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G007082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7716fcd145f6b61f : q11EdgeS000G007082P06AtanPositive.lo = N3.frac (511628059665049247157428696501997750752380431840037501404845606573901240933614238821010615751555930576665306477875549210779030368207977655264643304031640325636124996461968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_957b8b5156846187 : q11EdgeS000G007082P06AtanPositive.hi = N3.frac (511628059665347258013679980779600690928658840130638041461210758566509520285308257624816927029056846466056219232202719647339881129569658744875609473591210022186395697469670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P06AtanPositive_exact : atanP q11EdgeS000G007082P06AtanMagnitude = q11EdgeS000G007082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G007082P06AtanMagnitude q11EdgeS000G007082P06AtanReduced q11EdgeS000G007082P06AtanShifted q11EdgeS000G007082P06AtanPositive
    q11EdgeS000G007082P06AtanReduced_exact q11EdgeS000G007082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P06AtanMagnitude = N3.frac (2343936564260264359723) (21955340650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21955340650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955340649999999999 rfl
  have hInt7 : (1 : Int) * 21955340650000000000 < (2343936564260264359723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2321981223610264359722 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G007082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G007082P06AtanShifted.lo = N3.frac (160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa414437b86caf11
  have hBridge24 : q11EdgeS000G007082P06AtanShifted.hi = N3.frac (160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f3cba8a2d652ce1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (160910154613281618236308525650047050212748973257801648972007596472764624969034373574022618012998959729345134730008190342686716886746516300549118926306095328843 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (511628059665049247157428696501997750752380431840037501404845606573901240933614238821010615751555930576665306477875549210779030368207977655264643304031640325636124996461968673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P06AtanShifted.hi) = N3.frac (511628059665049247157428696501997750752380431840037501404845606573901240933614238821010615751555930576665306477875549210779030368207977655264643304031640325636124996461968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (160910154597657266741976973238842274357394594420069987095934124875746777429987224546081394389422112099830375619716287077478604585753115025743184690547782128053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (511628059665347258013679980779600690928658840130638041461210758566509520285308257624816927029056846466056219232202719647339881129569658744875609473591210022186395697469670111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P06AtanShifted.lo) = N3.frac (511628059665347258013679980779600690928658840130638041461210758566509520285308257624816927029056846466056219232202719647339881129569658744875609473591210022186395697469670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G007082P06AtanPositive.lo = N3.frac (511628059665049247157428696501997750752380431840037501404845606573901240933614238821010615751555930576665306477875549210779030368207977655264643304031640325636124996461968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7716fcd145f6b61f
  have hBridge46 : q11EdgeS000G007082P06AtanPositive.hi = N3.frac (511628059665347258013679980779600690928658840130638041461210758566509520285308257624816927029056846466056219232202719647339881129569658744875609473591210022186395697469670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_957b8b5156846187
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (511628059665049247157428696501997750752380431840037501404845606573901240933614238821010615751555930576665306477875549210779030368207977655264643304031640325636124996461968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (511628059665049247157428696501997750752380431840037501404845606573901240933614238821010615751555930576665306477875549210779030368207977655264643304031640325636124996461968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P06AtanShifted.hi) = q11EdgeS000G007082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (511628059665347258013679980779600690928658840130638041461210758566509520285308257624816927029056846466056219232202719647339881129569658744875609473591210022186395697469670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (511628059665347258013679980779600690928658840130638041461210758566509520285308257624816927029056846466056219232202719647339881129569658744875609473591210022186395697469670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P06AtanShifted.lo) = q11EdgeS000G007082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G007082P06AtanValue_exact : atanI q11EdgeS000G007082P06AtanArgument = q11EdgeS000G007082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G007082P06AtanArgument q11EdgeS000G007082P06AtanMagnitude q11EdgeS000G007082P06AtanPositive q11EdgeS000G007082P06AtanValue
    q11EdgeS000G007082P06AtanMagnitude_exact q11EdgeS000G007082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P06AtanArgument = N3.frac (2343936564260264359723) (21955340650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21955340650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955340649999999999 rfl
  have hInt7 : (0 : Int) * 21955340650000000000 ≤ (2343936564260264359723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2343936564260264359723 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G007082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P06AtanPositive.lo = N3.frac (511628059665049247157428696501997750752380431840037501404845606573901240933614238821010615751555930576665306477875549210779030368207977655264643304031640325636124996461968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7716fcd145f6b61f
  have hBridge10 : q11EdgeS000G007082P06AtanPositive.hi = N3.frac (511628059665347258013679980779600690928658840130638041461210758566509520285308257624816927029056846466056219232202719647339881129569658744875609473591210022186395697469670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_957b8b5156846187
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1716810148843 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (511628059665049247157428696501997750752380431840037501404845606573901240933614238821010615751555930576665306477875549210779030368207977655264643304031640325636124996461968673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 173044225494631987008591168358413489919955364413417994293917347295520399845411094739079435968821765689903019207075268905181819367902515777653999043792500728901416527748661248 rfl
  have hInt13 : (511628059665049247157428696501997750752380431840037501404845606573901240933614238821010615751555930576665306477875549210779030368207977655264643304031640325636124996461968673 : Int) * 1099511627776 < ((1716810148843 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 154622174355771814179729120294029185216930504395492791133360118650902593174696828204735900273001240440900737874093494202840828012340612066984186567904036871098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G007082P06AtanPositive.lo) = N3.frac (1716810148843) 1099511627776 := root129_rdn_cert (1716810148843 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1716810148845 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (511628059665347258013679980779600690928658840130638041461210758566509520285308257624816927029056846466056219232202719647339881129569658744875609473591210022186395697469670111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 173044227295997307177995892329391896143602933563246266101019031264718004881532869142442174602064011251766016493112069697350073097610123605525911484206473407319828135344603135 rfl
  have hInt17 : (511628059665347258013679980779600690928658840130638041461210758566509520285308257624816927029056846466056219232202719647339881129569658744875609473591210022186395697469670111 : Int) * 1099511627776 ≤ (1716810148845 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 154622172554406494010324396323050778993282935245664519326258434681704988138575053801373161639758994879037740588056693410672574282633004239112274127490064192680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G007082P06AtanPositive.hi) = N3.frac (1716810148845) 1099511627776 := root129_rup_cert (1716810148845 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G007082P06AtanValue.lo = N3.frac (1716810148843) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G007082P06AtanValue.hi = N3.frac (1716810148845) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716810148843 : Int) * 1099511627776 = (1716810148843 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G007082P06AtanPositive.lo) = q11EdgeS000G007082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716810148845 : Int) * 1099511627776 = (1716810148845 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G007082P06AtanPositive.hi) = q11EdgeS000G007082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G007082P06 : EV := ⟨⟨((-124543007651 : Rat) / 137438953472), ((-996344061205 : Rat) / 1099511627776)⟩, ⟨((749904228033 : Rat) / 2199023255552), ((749904228035 : Rat) / 2199023255552)⟩, ⟨((1716810148843 : Rat) / 1099511627776), ((1716810148845 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G007082P06AtU_exact : edge q11EdgeS000G007082P06U q11EdgeS000G007082Y = q11EdgeS000G007082P06 := by
  refine q11Edge082_exact q11EdgeS000G007082P06U q11EdgeS000G007082Y q11EdgeS000G007082P06LogArgument q11EdgeS000G007082P06AtanArgument q11EdgeS000G007082P06LogValue q11EdgeS000G007082P06AtanValue q11EdgeS000G007082P06
    q11EdgeS000G007082P06LogArgument_exact q11EdgeS000G007082P06AtanArgument_exact q11EdgeS000G007082P06LogValue_exact q11EdgeS000G007082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P06U = N3.frac (7031809692780793079169) (5000165455763525405000) := rfl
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
  have hInt18 : (0 : Int) * 5000165455763525405000 ≤ (7031809692780793079169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031809692780793079169 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G007082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000033091152705081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000033091152705080 rfl
  have hInt22 : (0 : Int) * 1000033091152705081 ≤ (13173204390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13173204390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G007082P06LogValue.lo = N3.frac (749904228033) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G007082P06LogValue.hi = N3.frac (749904228035) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749904228033 : Int) * (2199023255552 : Int) = (749904228033 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P06LogValue.lo) = N3.frac (749904228033) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749904228035 : Int) * (2199023255552 : Int) = (749904228035 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P06LogValue.hi) = N3.frac (749904228035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G007082P06AtanValue.lo = N3.frac (1716810148843) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G007082P06AtanValue.hi = N3.frac (1716810148845) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749904228033 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449119027519 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449119027519) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7031809692780793079169 : Int) * (-1449119027519 : Int) * (10995480118831757477959759298560000 : Int) = (-10189929223701181021726946856651711 : Int) * 5000165455763525405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10189929223701181021726946856651711) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13173204390000000 : Int) * (1716810148843 : Int) * (8590218842837310529656061952 : Int) = (176686648355743445474765625 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G007082Y * q11EdgeS000G007082P06AtanValue.lo) = N3.frac (176686648355743445474765625) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10189929223701181021726946856651711 : Int) * 8590218842837310529656061952 + (176686648355743445474765625 : Int) * 10995480118831757477959759298560000) * (10995480118831757477959759298560000 : Int) = (-9963770313805829411519246856651711 : Int) * 10995480118831757477959759298560000 * 8590218842837310529656061952 := rfl
  have hBridge57 : ((q11EdgeS000G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P06AtanValue.lo)) = N3.frac (-9963770313805829411519246856651711) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749904228035 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449119027517 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449119027517) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7031809692780793079169 : Int) * (-1449119027517 : Int) * (10995480118831757477959759298560000 : Int) = (-10189929223687117402341385270493373 : Int) * 5000165455763525405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10189929223687117402341385270493373) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13173204390000000 : Int) * (1716810148845 : Int) * (8590218842837310529656061952 : Int) = (176686648355949276793359375 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G007082Y * q11EdgeS000G007082P06AtanValue.hi) = N3.frac (176686648355949276793359375) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10189929223687117402341385270493373 : Int) * 8590218842837310529656061952 + (176686648355949276793359375 : Int) * 10995480118831757477959759298560000) * (10995480118831757477959759298560000 : Int) = (-9963770313791502328045885270493373 : Int) * 10995480118831757477959759298560000 * 8590218842837310529656061952 := rfl
  have hBridge77 : ((q11EdgeS000G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P06AtanValue.hi)) = N3.frac (-9963770313791502328045885270493373) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995480118831757477959759298560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-996344061208 : Int) * 10995480118831757477959759298560000 ≤ (-9963770313805829411519246856651711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9821864217246853014717691554955264 rfl
  have hInt80 : (-9963770313805829411519246856651711 : Int) * 1099511627776 < ((-996344061208 : Int)+1) * 10995480118831757477959759298560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1173615901584904463242067743604735 rfl
  have hBridge81 : (rdn ((q11EdgeS000G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P06AtanValue.lo))) = N3.frac (-996344061208) 1099511627776 := root129_rdn_cert (-996344061208 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995480118831757477959759298560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-996344061205 : Int)-1) * 10995480118831757477959759298560000 < (-9963770313791502328045885270493373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3583698850661763590381657812631551 rfl
  have hInt84 : (-9963770313791502328045885270493373 : Int) * 1099511627776 ≤ (-996344061205 : Int) * 10995480118831757477959759298560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7411781268169993887578101485928448 rfl
  have hBridge85 : (rup ((q11EdgeS000G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P06AtanValue.hi))) = N3.frac (-996344061205) 1099511627776 := root129_rup_cert (-996344061205 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G007082P06.g.lo = N3.frac (-124543007651) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-996344061208 : Int) * 137438953472 = (-124543007651 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P06AtanValue.lo))) = q11EdgeS000G007082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G007082P06.g.hi = N3.frac (-996344061205) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-996344061205 : Int) * 1099511627776 = (-996344061205 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P06AtanValue.hi))) = q11EdgeS000G007082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G007082P06.l.lo = N3.frac (749904228033) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749904228033 : Int) * 2199023255552 = (749904228033 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P06LogValue.lo) = q11EdgeS000G007082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G007082P06.l.hi = N3.frac (749904228035) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749904228035 : Int) * 2199023255552 = (749904228035 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P06LogValue.hi) = q11EdgeS000G007082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G007082P06.a.lo = N3.frac (1716810148843) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1716810148843 : Int) * 1099511627776 = (1716810148843 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G007082P06AtanValue.lo = q11EdgeS000G007082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G007082P06.a.hi = N3.frac (1716810148845) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1716810148845 : Int) * 1099511627776 = (1716810148845 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G007082P06AtanValue.hi = q11EdgeS000G007082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G007082P06_exact : edge (q11EdgeS000G007082X - pinnedEdge 6) q11EdgeS000G007082Y = q11EdgeS000G007082P06 := by
  rw [q11EdgeS000G007082P06U_exact]
  exact q11EdgeS000G007082P06AtU_exact

end Li2Lean.P0.Q11Data
end
