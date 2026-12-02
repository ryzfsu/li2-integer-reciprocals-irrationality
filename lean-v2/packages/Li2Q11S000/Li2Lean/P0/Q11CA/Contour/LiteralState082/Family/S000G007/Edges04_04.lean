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
def q11EdgeS000G007082P04U : Rat := ((8281851056721674430419 : Rat) / 5000165455763525405000)
def q11EdgeS000G007082P04LogArgument : Rat := ((68593395258569433305630901328448588072515561 : Rat) / 25001654585010863733774739594080414025000000)
def q11EdgeS000G007082P04AtanArgument : Rat := ((8281851056721674430419 : Rat) / 65866021950000000000)
theorem q11EdgeS000G007082P04U_exact : q11EdgeS000G007082X - pinnedEdge 4 = q11EdgeS000G007082P04U := by
  have hBridge1 : q11EdgeS000G007082X = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031975148544318484169 : Int) * 32 - (24 : Int) * 5000165455763525405000) * (5000165455763525405000 : Int) = (8281851056721674430419 : Int) * 5000165455763525405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G007082X - pinnedEdge 4) = N3.frac (8281851056721674430419) (5000165455763525405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G007082P04U = N3.frac (8281851056721674430419) (5000165455763525405000) := rfl
  have hInt9 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8281851056721674430419 : Int) * 5000165455763525405000 = (8281851056721674430419 : Int) * 5000165455763525405000 := rfl
  have hBridge12 : (q11EdgeS000G007082X - pinnedEdge 4) = q11EdgeS000G007082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G007082P04LogArgument_exact : q11EdgeS000G007082P04U ^ 2 + q11EdgeS000G007082Y ^ 2 = q11EdgeS000G007082P04LogArgument := by
  have hBridge1 : q11EdgeS000G007082P04U = N3.frac (8281851056721674430419) (5000165455763525405000) := rfl
  have hInt2 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8281851056721674430419 : Int) * (8281851056721674430419 : Int) * (25001654585010863733774739594080414025000000 : Int) = (68589056925721915423828401328448588072515561 : Int) * 5000165455763525405000 * 5000165455763525405000 := rfl
  have hBridge6 : (q11EdgeS000G007082P04U * q11EdgeS000G007082P04U) = N3.frac (68589056925721915423828401328448588072515561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P04U ^ 2) = (q11EdgeS000G007082P04U * q11EdgeS000G007082P04U) := pow_two q11EdgeS000G007082P04U
  have hBridge8 : (q11EdgeS000G007082P04U ^ 2) = N3.frac (68589056925721915423828401328448588072515561) (25001654585010863733774739594080414025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68589056925721915423828401328448588072515561 : Int) * 1000066183400434549350989583763216561 + (173533313900715272100000000000000 : Int) * 25001654585010863733774739594080414025000000) * (25001654585010863733774739594080414025000000 : Int) = (68593395258569433305630901328448588072515561 : Int) * 25001654585010863733774739594080414025000000 * 1000066183400434549350989583763216561 := rfl
  have hBridge21 : ((q11EdgeS000G007082P04U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = N3.frac (68593395258569433305630901328448588072515561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G007082P04LogArgument = N3.frac (68593395258569433305630901328448588072515561) (25001654585010863733774739594080414025000000) := rfl
  have hInt23 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68593395258569433305630901328448588072515561 : Int) * 25001654585010863733774739594080414025000000 = (68593395258569433305630901328448588072515561 : Int) * 25001654585010863733774739594080414025000000 := rfl
  have hBridge26 : ((q11EdgeS000G007082P04U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = q11EdgeS000G007082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G007082P04AtanArgument_exact : q11EdgeS000G007082P04U / q11EdgeS000G007082Y = q11EdgeS000G007082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G007082P04U = N3.frac (8281851056721674430419) (5000165455763525405000) := rfl
  have hBridge2 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13173204390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8281851056721674430419 : Int) * 1000033091152705081 * (65866021950000000000 : Int) = (8281851056721674430419 : Int) * 5000165455763525405000 * (13173204390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G007082P04U / q11EdgeS000G007082Y) = N3.frac (8281851056721674430419) (65866021950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G007082P04AtanArgument = N3.frac (8281851056721674430419) (65866021950000000000) := rfl
  have hInt10 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8281851056721674430419 : Int) * 65866021950000000000 = (8281851056721674430419 : Int) * 65866021950000000000 := rfl
  have hBridge13 : (q11EdgeS000G007082P04U / q11EdgeS000G007082Y) = q11EdgeS000G007082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G007082P04LogK : Int := 2
def q11EdgeS000G007082P04LogDown : Rat := ((377071222521 : Rat) / 549755813888)
def q11EdgeS000G007082P04LogUp : Rat := ((754142445043 : Rat) / 1099511627776)
def q11EdgeS000G007082P04LogY : Rat := ((-172684591367 : Rat) / 926827036409)
theorem q11EdgeS000G007082P04LogK_exact : logRed q11EdgeS000G007082P04LogArgument = q11EdgeS000G007082P04LogK := by
  have hBridge1 : q11EdgeS000G007082P04LogArgument = N3.frac (68593395258569433305630901328448588072515561) (25001654585010863733774739594080414025000000) := rfl
  have hInt2 : (25001654585010863733774739594080414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8512735361557914559657070047454558194657959 : Int) * 68593395258569433305630901328448588072515561 + (23355151132158131243195672764502145192328204 : Int) * 25001654585010863733774739594080414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G007082P04LogArgument.num = (68593395258569433305630901328448588072515561 : Int) ∧ q11EdgeS000G007082P04LogArgument.den = (25001654585010863733774739594080414025000000 : Nat) := N3.canonical hInt2 (-8512735361557914559657070047454558194657959) (23355151132158131243195672764502145192328204) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68593395258569433305630901328448588072515561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68593395258569433305630901328448588072515561 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68593395258569433305630901328448588072515561 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (68593395258569433305630901328448588072515561 : Int) * 1 * (50003309170021727467549479188160828050000000 : Int) = (68593395258569433305630901328448588072515561 : Int) * 25001654585010863733774739594080414025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G007082P04LogArgument / pow2z (1 : Int)) = N3.frac (68593395258569433305630901328448588072515561) (50003309170021727467549479188160828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50003309170021727467549479188160828050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50003309170021727467549479188160828049999999 rfl
  have hInt41 : (4 : Int) * 50003309170021727467549479188160828050000000 < (68593395258569433305630901328448588072515561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5766949095621390046694787232702452017546682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G007082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G007082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G007082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68593395258569433305630901328448588072515561 : Int) - (Nat.log2 25001654585010863733774739594080414025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G007082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G007082P04LogDown_exact : rdn (q11EdgeS000G007082P04LogArgument / pow2z q11EdgeS000G007082P04LogK) = q11EdgeS000G007082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G007082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P04LogArgument = N3.frac (68593395258569433305630901328448588072515561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100006618340043454935098958376321656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68593395258569433305630901328448588072515561 : Int) * 1 * (100006618340043454935098958376321656100000000 : Int) = (68593395258569433305630901328448588072515561 : Int) * 25001654585010863733774739594080414025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P04LogArgument / pow2z q11EdgeS000G007082P04LogK) = N3.frac (68593395258569433305630901328448588072515561) (100006618340043454935098958376321656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100006618340043454935098958376321656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754142445042 : Int) * 100006618340043454935098958376321656100000000 ≤ (68593395258569433305630901328448588072515561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89747545707430932141947798831808745999822336 rfl
  have hInt18 : (68593395258569433305630901328448588072515561 : Int) * 1099511627776 < ((754142445042 : Int)+1) * 100006618340043454935098958376321656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10259072632612522793151159544512910100177663 rfl
  have hBridge19 : (rdn (q11EdgeS000G007082P04LogArgument / pow2z q11EdgeS000G007082P04LogK)) = N3.frac (754142445042) 1099511627776 := root129_rdn_cert (754142445042 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P04LogDown = N3.frac (377071222521) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754142445042 : Int) * 549755813888 = (377071222521 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G007082P04LogArgument / pow2z q11EdgeS000G007082P04LogK)) = q11EdgeS000G007082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P04LogUp_exact : rup (q11EdgeS000G007082P04LogArgument / pow2z q11EdgeS000G007082P04LogK) = q11EdgeS000G007082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G007082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P04LogArgument = N3.frac (68593395258569433305630901328448588072515561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100006618340043454935098958376321656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68593395258569433305630901328448588072515561 : Int) * 1 * (100006618340043454935098958376321656100000000 : Int) = (68593395258569433305630901328448588072515561 : Int) * 25001654585010863733774739594080414025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P04LogArgument / pow2z q11EdgeS000G007082P04LogK) = N3.frac (68593395258569433305630901328448588072515561) (100006618340043454935098958376321656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100006618340043454935098958376321656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754142445043 : Int)-1) * 100006618340043454935098958376321656100000000 < (68593395258569433305630901328448588072515561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89747545707430932141947798831808745999822335 rfl
  have hInt18 : (68593395258569433305630901328448588072515561 : Int) * 1099511627776 ≤ (754142445043 : Int) * 100006618340043454935098958376321656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10259072632612522793151159544512910100177664 rfl
  have hBridge19 : (rup (q11EdgeS000G007082P04LogArgument / pow2z q11EdgeS000G007082P04LogK)) = N3.frac (754142445043) 1099511627776 := root129_rup_cert (754142445043 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P04LogUp = N3.frac (754142445043) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754142445043 : Int) * 1099511627776 = (754142445043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G007082P04LogArgument / pow2z q11EdgeS000G007082P04LogK)) = q11EdgeS000G007082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P04LogY_exact : logCoordinate q11EdgeS000G007082P04LogDown = q11EdgeS000G007082P04LogY := by
  have hBridge1 : q11EdgeS000G007082P04LogDown = N3.frac (377071222521) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((377071222521 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-172684591367 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G007082P04LogDown - (1 : Rat)) = N3.frac (-172684591367) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((377071222521 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926827036409 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G007082P04LogDown + (1 : Rat)) = N3.frac (926827036409) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-172684591367 : Int) * 549755813888 * (926827036409 : Int) = (-172684591367 : Int) * 549755813888 * (926827036409 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G007082P04LogDown - (1 : Rat)) / (q11EdgeS000G007082P04LogDown + (1 : Rat))) = N3.frac (-172684591367) (926827036409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G007082P04LogDown = ((q11EdgeS000G007082P04LogDown - (1 : Rat)) / (q11EdgeS000G007082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G007082P04LogDown = N3.frac (-172684591367) (926827036409) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G007082P04LogY = N3.frac (-172684591367) (926827036409) := rfl
  have hInt23 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-172684591367 : Int) * 926827036409 = (-172684591367 : Int) * 926827036409 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G007082P04LogDown = q11EdgeS000G007082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G007082P04LogH0 : Rat := ((1639807435621110848648857824607406842334803423107393200634396850302443565843106598753944793519247331141463440272082760756908 : Rat) / 1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465)
def q11EdgeS000G007082P04LogH1 : Rat := ((642318084850011991381699119686034169167475772829417722245745673312952892788937721904740774549143587 : Rat) / 1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265)
def q11EdgeS000G007082P04LogH2 : Rat := ((450458210051969752336066210213754168267241844899081275810133204239613889888 : Rat) / 2196318923200722163292622511281327012276066674375753416998458429354052487065)
def q11EdgeS000G007082P04LogH3 : Rat := ((75080062969495073739472184131070682847499518125455 : Rat) / 511361480792631627661114463333292998359570427309973)
def q11EdgeS000G007082P04LogH4 : Rat := ((9717471622465877866126292 : Rat) / 85041827186450291349912819)
def q11EdgeS000G007082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P04LogP1 : Rat := ((29819968095587770928689 : Rat) / 859008355418689811615281)
def q11EdgeS000G007082P04LogP2 : Rat := ((889230497221872549706694475019521929523258721 : Rat) / 737895354679122117837106007695949492582352708961)
def q11EdgeS000G007082P04LogP3 : Rat := ((26516825056779889403580612116019618566679023336571193480467788346769 : Rat) / 633858275094003510329761186516977492720365562590405026550781653493233041)
def q11EdgeS000G007082P04LogP4 : Rat := ((790730877189458684341909692810876750757746042621393912900733407984844030473785307102555841 : Rat) / 544489554457027427562488954704214848290880544239129522591482866827585865725598273258215169699521)
def q11EdgeS000G007082P04LogP5 : Rat := ((23579569529985789859425138848088435939520473799715675823059070404414022885359945295506386678200765209430051422449 : Rat) / 467721076716786277722436395509966092189694900082025841995564585202592646649587319593845881101551673265368262108421980401)
def q11EdgeS000G007082P04LogP6 : Rat := ((703142011091869784892158770429589724075365589991378306237572520122655603864540876339128312041061875986166928110375689669612874192739361 : Rat) / 401776312905145430811970873649526741596575503692429764631674803730744192239198150316910722740518155107739698759219002616067960515672378734107681)
theorem q11EdgeS000G007082P04LogH6_exact : hsum (q11EdgeS000G007082P04LogY ^ 2) 6 0 = q11EdgeS000G007082P04LogH6 := by
  have hBridge1 : q11EdgeS000G007082P04LogY = N3.frac (-172684591367) (926827036409) := rfl
  have hInt2 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172684591367 : Int) * (-172684591367 : Int) * (859008355418689811615281 : Int) = (29819968095587770928689 : Int) * 926827036409 * 926827036409 := rfl
  have hBridge6 : (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) = N3.frac (29819968095587770928689) (859008355418689811615281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P04LogY ^ 2) = (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) := pow_two q11EdgeS000G007082P04LogY
  have hBridge8 : (q11EdgeS000G007082P04LogY ^ 2) = N3.frac (29819968095587770928689) (859008355418689811615281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G007082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G007082P04LogH5_exact : hsum (q11EdgeS000G007082P04LogY ^ 2) 5 1 = q11EdgeS000G007082P04LogH5 := by
  have hBridge1 : q11EdgeS000G007082P04LogY = N3.frac (-172684591367) (926827036409) := rfl
  have hInt2 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172684591367 : Int) * (-172684591367 : Int) * (859008355418689811615281 : Int) = (29819968095587770928689 : Int) * 926827036409 * 926827036409 := rfl
  have hBridge6 : (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) = N3.frac (29819968095587770928689) (859008355418689811615281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P04LogY ^ 2) = (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) := pow_two q11EdgeS000G007082P04LogY
  have hBridge8 : (q11EdgeS000G007082P04LogY ^ 2) = N3.frac (29819968095587770928689) (859008355418689811615281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29819968095587770928689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 859008355418689811615281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH6)) = q11EdgeS000G007082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P04LogY ^ 2) 5 0 q11EdgeS000G007082P04LogH6 q11EdgeS000G007082P04LogH5 q11EdgeS000G007082P04LogH6_exact hBridge32
theorem q11EdgeS000G007082P04LogH4_exact : hsum (q11EdgeS000G007082P04LogY ^ 2) 4 2 = q11EdgeS000G007082P04LogH4 := by
  have hBridge1 : q11EdgeS000G007082P04LogY = N3.frac (-172684591367) (926827036409) := rfl
  have hInt2 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172684591367 : Int) * (-172684591367 : Int) * (859008355418689811615281 : Int) = (29819968095587770928689 : Int) * 926827036409 * 926827036409 := rfl
  have hBridge6 : (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) = N3.frac (29819968095587770928689) (859008355418689811615281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P04LogY ^ 2) = (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) := pow_two q11EdgeS000G007082P04LogY
  have hBridge8 : (q11EdgeS000G007082P04LogY ^ 2) = N3.frac (29819968095587770928689) (859008355418689811615281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P04LogH4 = N3.frac (9717471622465877866126292) (85041827186450291349912819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9449091909605587927768091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29819968095587770928689 : Int) * (1 : Int) * (9449091909605587927768091 : Int) = (29819968095587770928689 : Int) * 859008355418689811615281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH5) = N3.frac (29819968095587770928689) (9449091909605587927768091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9449091909605587927768091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85041827186450291349912819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9449091909605587927768091 + (29819968095587770928689 : Int) * 9) * (85041827186450291349912819 : Int) = (9717471622465877866126292 : Int) * 9 * 9449091909605587927768091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH5)) = N3.frac (9717471622465877866126292) (85041827186450291349912819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85041827186450291349912819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85041827186450291349912819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9717471622465877866126292 : Int) * 85041827186450291349912819 = (9717471622465877866126292 : Int) * 85041827186450291349912819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH5)) = q11EdgeS000G007082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P04LogY ^ 2) 4 1 q11EdgeS000G007082P04LogH5 q11EdgeS000G007082P04LogH4 q11EdgeS000G007082P04LogH5_exact hBridge32
theorem q11EdgeS000G007082P04LogH3_exact : hsum (q11EdgeS000G007082P04LogY ^ 2) 3 3 = q11EdgeS000G007082P04LogH3 := by
  have hBridge1 : q11EdgeS000G007082P04LogY = N3.frac (-172684591367) (926827036409) := rfl
  have hInt2 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172684591367 : Int) * (-172684591367 : Int) * (859008355418689811615281 : Int) = (29819968095587770928689 : Int) * 926827036409 * 926827036409 := rfl
  have hBridge6 : (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) = N3.frac (29819968095587770928689) (859008355418689811615281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P04LogY ^ 2) = (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) := pow_two q11EdgeS000G007082P04LogY
  have hBridge8 : (q11EdgeS000G007082P04LogY ^ 2) = N3.frac (29819968095587770928689) (859008355418689811615281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P04LogH3 = N3.frac (75080062969495073739472184131070682847499518125455) (511361480792631627661114463333292998359570427309973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P04LogH4 = N3.frac (9717471622465877866126292) (85041827186450291349912819) := rfl
  have hInt19 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85041827186450291349912819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73051640113233089665873494761898999765652918187139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29819968095587770928689 : Int) * (9717471622465877866126292 : Int) * (73051640113233089665873494761898999765652918187139 : Int) = (289774693751712010514098481310240440263799991188 : Int) * 859008355418689811615281 * 85041827186450291349912819 := rfl
  have hBridge23 : ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH4) = N3.frac (289774693751712010514098481310240440263799991188) (73051640113233089665873494761898999765652918187139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73051640113233089665873494761898999765652918187139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (511361480792631627661114463333292998359570427309973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73051640113233089665873494761898999765652918187139 + (289774693751712010514098481310240440263799991188 : Int) * 7) * (511361480792631627661114463333292998359570427309973 : Int) = (75080062969495073739472184131070682847499518125455 : Int) * 7 * 73051640113233089665873494761898999765652918187139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH4)) = N3.frac (75080062969495073739472184131070682847499518125455) (511361480792631627661114463333292998359570427309973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (511361480792631627661114463333292998359570427309973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (511361480792631627661114463333292998359570427309973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75080062969495073739472184131070682847499518125455 : Int) * 511361480792631627661114463333292998359570427309973 = (75080062969495073739472184131070682847499518125455 : Int) * 511361480792631627661114463333292998359570427309973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH4)) = q11EdgeS000G007082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P04LogY ^ 2) 3 2 q11EdgeS000G007082P04LogH4 q11EdgeS000G007082P04LogH3 q11EdgeS000G007082P04LogH4_exact hBridge32
theorem q11EdgeS000G007082P04LogH2_exact : hsum (q11EdgeS000G007082P04LogY ^ 2) 2 4 = q11EdgeS000G007082P04LogH2 := by
  have hBridge1 : q11EdgeS000G007082P04LogY = N3.frac (-172684591367) (926827036409) := rfl
  have hInt2 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172684591367 : Int) * (-172684591367 : Int) * (859008355418689811615281 : Int) = (29819968095587770928689 : Int) * 926827036409 * 926827036409 := rfl
  have hBridge6 : (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) = N3.frac (29819968095587770928689) (859008355418689811615281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P04LogY ^ 2) = (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) := pow_two q11EdgeS000G007082P04LogY
  have hBridge8 : (q11EdgeS000G007082P04LogY ^ 2) = N3.frac (29819968095587770928689) (859008355418689811615281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P04LogH2 = N3.frac (450458210051969752336066210213754168267241844899081275810133204239613889888) (2196318923200722163292622511281327012276066674375753416998458429354052487065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P04LogH3 = N3.frac (75080062969495073739472184131070682847499518125455) (511361480792631627661114463333292998359570427309973) := rfl
  have hInt19 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (511361480792631627661114463333292998359570427309973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (439263784640144432658524502256265402455213334875150683399691685870810497413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29819968095587770928689 : Int) * (75080062969495073739472184131070682847499518125455 : Int) * (439263784640144432658524502256265402455213334875150683399691685870810497413 : Int) = (2238885082365063935508341591497753162405702004786118482088303673760678495 : Int) * 859008355418689811615281 * 511361480792631627661114463333292998359570427309973 := rfl
  have hBridge23 : ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH3) = N3.frac (2238885082365063935508341591497753162405702004786118482088303673760678495) (439263784640144432658524502256265402455213334875150683399691685870810497413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (439263784640144432658524502256265402455213334875150683399691685870810497413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2196318923200722163292622511281327012276066674375753416998458429354052487065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 439263784640144432658524502256265402455213334875150683399691685870810497413 + (2238885082365063935508341591497753162405702004786118482088303673760678495 : Int) * 5) * (2196318923200722163292622511281327012276066674375753416998458429354052487065 : Int) = (450458210051969752336066210213754168267241844899081275810133204239613889888 : Int) * 5 * 439263784640144432658524502256265402455213334875150683399691685870810497413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH3)) = N3.frac (450458210051969752336066210213754168267241844899081275810133204239613889888) (2196318923200722163292622511281327012276066674375753416998458429354052487065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2196318923200722163292622511281327012276066674375753416998458429354052487065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2196318923200722163292622511281327012276066674375753416998458429354052487065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (450458210051969752336066210213754168267241844899081275810133204239613889888 : Int) * 2196318923200722163292622511281327012276066674375753416998458429354052487065 = (450458210051969752336066210213754168267241844899081275810133204239613889888 : Int) * 2196318923200722163292622511281327012276066674375753416998458429354052487065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH3)) = q11EdgeS000G007082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P04LogY ^ 2) 2 3 q11EdgeS000G007082P04LogH3 q11EdgeS000G007082P04LogH2 q11EdgeS000G007082P04LogH3_exact hBridge32
theorem q11EdgeS000G007082P04LogH1_exact : hsum (q11EdgeS000G007082P04LogY ^ 2) 1 5 = q11EdgeS000G007082P04LogH1 := by
  have hBridge1 : q11EdgeS000G007082P04LogY = N3.frac (-172684591367) (926827036409) := rfl
  have hInt2 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172684591367 : Int) * (-172684591367 : Int) * (859008355418689811615281 : Int) = (29819968095587770928689 : Int) * 926827036409 * 926827036409 := rfl
  have hBridge6 : (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) = N3.frac (29819968095587770928689) (859008355418689811615281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P04LogY ^ 2) = (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) := pow_two q11EdgeS000G007082P04LogY
  have hBridge8 : (q11EdgeS000G007082P04LogY ^ 2) = N3.frac (29819968095587770928689) (859008355418689811615281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P04LogH1 = N3.frac (642318084850011991381699119686034169167475772829417722245745673312952892788937721904740774549143587) (1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P04LogH2 = N3.frac (450458210051969752336066210213754168267241844899081275810133204239613889888) (2196318923200722163292622511281327012276066674375753416998458429354052487065) := rfl
  have hInt19 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2196318923200722163292622511281327012276066674375753416998458429354052487065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29819968095587770928689 : Int) * (450458210051969752336066210213754168267241844899081275810133204239613889888 : Int) * (1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265 : Int) = (13432649452145312547024377002666019391508744233223123652582962127091217875871716291502253546196832 : Int) * 859008355418689811615281 * 2196318923200722163292622511281327012276066674375753416998458429354052487065 := rfl
  have hBridge23 : ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH2) = N3.frac (13432649452145312547024377002666019391508744233223123652582962127091217875871716291502253546196832) (1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265 + (13432649452145312547024377002666019391508744233223123652582962127091217875871716291502253546196832 : Int) * 3) * (1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265 : Int) = (642318084850011991381699119686034169167475772829417722245745673312952892788937721904740774549143587 : Int) * 3 * 1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH2)) = N3.frac (642318084850011991381699119686034169167475772829417722245745673312952892788937721904740774549143587) (1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (642318084850011991381699119686034169167475772829417722245745673312952892788937721904740774549143587 : Int) * 1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265 = (642318084850011991381699119686034169167475772829417722245745673312952892788937721904740774549143587 : Int) * 1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH2)) = q11EdgeS000G007082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P04LogY ^ 2) 1 4 q11EdgeS000G007082P04LogH2 q11EdgeS000G007082P04LogH1 q11EdgeS000G007082P04LogH2_exact hBridge32
theorem q11EdgeS000G007082P04LogH0_exact : hsum (q11EdgeS000G007082P04LogY ^ 2) 0 6 = q11EdgeS000G007082P04LogH0 := by
  have hBridge1 : q11EdgeS000G007082P04LogY = N3.frac (-172684591367) (926827036409) := rfl
  have hInt2 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172684591367 : Int) * (-172684591367 : Int) * (859008355418689811615281 : Int) = (29819968095587770928689 : Int) * 926827036409 * 926827036409 := rfl
  have hBridge6 : (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) = N3.frac (29819968095587770928689) (859008355418689811615281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P04LogY ^ 2) = (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) := pow_two q11EdgeS000G007082P04LogY
  have hBridge8 : (q11EdgeS000G007082P04LogY ^ 2) = N3.frac (29819968095587770928689) (859008355418689811615281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P04LogH0 = N3.frac (1639807435621110848648857824607406842334803423107393200634396850302443565843106598753944793519247331141463440272082760756908) (1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P04LogH1 = N3.frac (642318084850011991381699119686034169167475772829417722245745673312952892788937721904740774549143587) (1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265) := rfl
  have hInt19 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29819968095587770928689 : Int) * (642318084850011991381699119686034169167475772829417722245745673312952892788937721904740774549143587 : Int) * (1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465 : Int) = (19153904797446396340615714165374332897510594323173658119765562575460045202286536361268815502370783276962412066400598667443 : Int) * 859008355418689811615281 * 1886656306193600036504024228050104449327901085788583795779488133557585024739198016839715563008840265 := rfl
  have hBridge23 : ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH1) = N3.frac (19153904797446396340615714165374332897510594323173658119765562575460045202286536361268815502370783276962412066400598667443) (1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465 + (19153904797446396340615714165374332897510594323173658119765562575460045202286536361268815502370783276962412066400598667443 : Int) * 1) * (1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465 : Int) = (1639807435621110848648857824607406842334803423107393200634396850302443565843106598753944793519247331141463440272082760756908 : Int) * 1 * 1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH1)) = N3.frac (1639807435621110848648857824607406842334803423107393200634396850302443565843106598753944793519247331141463440272082760756908) (1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1639807435621110848648857824607406842334803423107393200634396850302443565843106598753944793519247331141463440272082760756908 : Int) * 1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465 = (1639807435621110848648857824607406842334803423107393200634396850302443565843106598753944793519247331141463440272082760756908 : Int) * 1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P04LogY ^ 2) * q11EdgeS000G007082P04LogH1)) = q11EdgeS000G007082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P04LogY ^ 2) 0 5 q11EdgeS000G007082P04LogH1 q11EdgeS000G007082P04LogH0 q11EdgeS000G007082P04LogH1_exact hBridge32
theorem q11EdgeS000G007082P04LogP0_exact : (q11EdgeS000G007082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P04LogP0 := by
  have hBridge1 : q11EdgeS000G007082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G007082P04LogP1_exact : (q11EdgeS000G007082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P04LogP1 := by
  have hBridge1 : q11EdgeS000G007082P04LogP1 = N3.frac (29819968095587770928689) (859008355418689811615281) := rfl
  have hBridge2 : q11EdgeS000G007082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P04LogY = N3.frac (-172684591367) (926827036409) := rfl
  have hInt4 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172684591367 : Int) * (-172684591367 : Int) * (859008355418689811615281 : Int) = (29819968095587770928689 : Int) * 926827036409 * 926827036409 := rfl
  have hBridge8 : (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) = N3.frac (29819968095587770928689) (859008355418689811615281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P04LogY ^ 2) = (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) := pow_two q11EdgeS000G007082P04LogY
  have hBridge10 : (q11EdgeS000G007082P04LogY ^ 2) = N3.frac (29819968095587770928689) (859008355418689811615281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29819968095587770928689 : Int) * (859008355418689811615281 : Int) = (29819968095587770928689 : Int) * 1 * 859008355418689811615281 := rfl
  have hBridge15 : (q11EdgeS000G007082P04LogP0 * (q11EdgeS000G007082P04LogY ^ 2)) = N3.frac (29819968095587770928689) (859008355418689811615281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29819968095587770928689 : Int) * 859008355418689811615281 = (29819968095587770928689 : Int) * 859008355418689811615281 := rfl
  have hBridge19 : (q11EdgeS000G007082P04LogP0 * (q11EdgeS000G007082P04LogY ^ 2)) = q11EdgeS000G007082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P04LogY ^ 2) 0 q11EdgeS000G007082P04LogP0 q11EdgeS000G007082P04LogP1 q11EdgeS000G007082P04LogP0_exact hBridge19
theorem q11EdgeS000G007082P04LogP2_exact : (q11EdgeS000G007082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P04LogP2 := by
  have hBridge1 : q11EdgeS000G007082P04LogP2 = N3.frac (889230497221872549706694475019521929523258721) (737895354679122117837106007695949492582352708961) := rfl
  have hBridge2 : q11EdgeS000G007082P04LogP1 = N3.frac (29819968095587770928689) (859008355418689811615281) := rfl
  have hBridge3 : q11EdgeS000G007082P04LogY = N3.frac (-172684591367) (926827036409) := rfl
  have hInt4 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172684591367 : Int) * (-172684591367 : Int) * (859008355418689811615281 : Int) = (29819968095587770928689 : Int) * 926827036409 * 926827036409 := rfl
  have hBridge8 : (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) = N3.frac (29819968095587770928689) (859008355418689811615281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P04LogY ^ 2) = (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) := pow_two q11EdgeS000G007082P04LogY
  have hBridge10 : (q11EdgeS000G007082P04LogY ^ 2) = N3.frac (29819968095587770928689) (859008355418689811615281) := hBridge9.trans hBridge8
  have hInt11 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (737895354679122117837106007695949492582352708961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29819968095587770928689 : Int) * (29819968095587770928689 : Int) * (737895354679122117837106007695949492582352708961 : Int) = (889230497221872549706694475019521929523258721 : Int) * 859008355418689811615281 * 859008355418689811615281 := rfl
  have hBridge15 : (q11EdgeS000G007082P04LogP1 * (q11EdgeS000G007082P04LogY ^ 2)) = N3.frac (889230497221872549706694475019521929523258721) (737895354679122117837106007695949492582352708961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (737895354679122117837106007695949492582352708961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (737895354679122117837106007695949492582352708961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (889230497221872549706694475019521929523258721 : Int) * 737895354679122117837106007695949492582352708961 = (889230497221872549706694475019521929523258721 : Int) * 737895354679122117837106007695949492582352708961 := rfl
  have hBridge19 : (q11EdgeS000G007082P04LogP1 * (q11EdgeS000G007082P04LogY ^ 2)) = q11EdgeS000G007082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P04LogY ^ 2) 1 q11EdgeS000G007082P04LogP1 q11EdgeS000G007082P04LogP2 q11EdgeS000G007082P04LogP1_exact hBridge19
theorem q11EdgeS000G007082P04LogP3_exact : (q11EdgeS000G007082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P04LogP3 := by
  have hBridge1 : q11EdgeS000G007082P04LogP3 = N3.frac (26516825056779889403580612116019618566679023336571193480467788346769) (633858275094003510329761186516977492720365562590405026550781653493233041) := rfl
  have hBridge2 : q11EdgeS000G007082P04LogP2 = N3.frac (889230497221872549706694475019521929523258721) (737895354679122117837106007695949492582352708961) := rfl
  have hBridge3 : q11EdgeS000G007082P04LogY = N3.frac (-172684591367) (926827036409) := rfl
  have hInt4 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172684591367 : Int) * (-172684591367 : Int) * (859008355418689811615281 : Int) = (29819968095587770928689 : Int) * 926827036409 * 926827036409 := rfl
  have hBridge8 : (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) = N3.frac (29819968095587770928689) (859008355418689811615281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P04LogY ^ 2) = (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) := pow_two q11EdgeS000G007082P04LogY
  have hBridge10 : (q11EdgeS000G007082P04LogY ^ 2) = N3.frac (29819968095587770928689) (859008355418689811615281) := hBridge9.trans hBridge8
  have hInt11 : (737895354679122117837106007695949492582352708961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (633858275094003510329761186516977492720365562590405026550781653493233041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (889230497221872549706694475019521929523258721 : Int) * (29819968095587770928689 : Int) * (633858275094003510329761186516977492720365562590405026550781653493233041 : Int) = (26516825056779889403580612116019618566679023336571193480467788346769 : Int) * 737895354679122117837106007695949492582352708961 * 859008355418689811615281 := rfl
  have hBridge15 : (q11EdgeS000G007082P04LogP2 * (q11EdgeS000G007082P04LogY ^ 2)) = N3.frac (26516825056779889403580612116019618566679023336571193480467788346769) (633858275094003510329761186516977492720365562590405026550781653493233041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (633858275094003510329761186516977492720365562590405026550781653493233041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (633858275094003510329761186516977492720365562590405026550781653493233041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26516825056779889403580612116019618566679023336571193480467788346769 : Int) * 633858275094003510329761186516977492720365562590405026550781653493233041 = (26516825056779889403580612116019618566679023336571193480467788346769 : Int) * 633858275094003510329761186516977492720365562590405026550781653493233041 := rfl
  have hBridge19 : (q11EdgeS000G007082P04LogP2 * (q11EdgeS000G007082P04LogY ^ 2)) = q11EdgeS000G007082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P04LogY ^ 2) 2 q11EdgeS000G007082P04LogP2 q11EdgeS000G007082P04LogP3 q11EdgeS000G007082P04LogP2_exact hBridge19
theorem q11EdgeS000G007082P04LogP4_exact : (q11EdgeS000G007082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P04LogP4 := by
  have hBridge1 : q11EdgeS000G007082P04LogP4 = N3.frac (790730877189458684341909692810876750757746042621393912900733407984844030473785307102555841) (544489554457027427562488954704214848290880544239129522591482866827585865725598273258215169699521) := rfl
  have hBridge2 : q11EdgeS000G007082P04LogP3 = N3.frac (26516825056779889403580612116019618566679023336571193480467788346769) (633858275094003510329761186516977492720365562590405026550781653493233041) := rfl
  have hBridge3 : q11EdgeS000G007082P04LogY = N3.frac (-172684591367) (926827036409) := rfl
  have hInt4 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172684591367 : Int) * (-172684591367 : Int) * (859008355418689811615281 : Int) = (29819968095587770928689 : Int) * 926827036409 * 926827036409 := rfl
  have hBridge8 : (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) = N3.frac (29819968095587770928689) (859008355418689811615281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P04LogY ^ 2) = (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) := pow_two q11EdgeS000G007082P04LogY
  have hBridge10 : (q11EdgeS000G007082P04LogY ^ 2) = N3.frac (29819968095587770928689) (859008355418689811615281) := hBridge9.trans hBridge8
  have hInt11 : (633858275094003510329761186516977492720365562590405026550781653493233041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (544489554457027427562488954704214848290880544239129522591482866827585865725598273258215169699521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26516825056779889403580612116019618566679023336571193480467788346769 : Int) * (29819968095587770928689 : Int) * (544489554457027427562488954704214848290880544239129522591482866827585865725598273258215169699521 : Int) = (790730877189458684341909692810876750757746042621393912900733407984844030473785307102555841 : Int) * 633858275094003510329761186516977492720365562590405026550781653493233041 * 859008355418689811615281 := rfl
  have hBridge15 : (q11EdgeS000G007082P04LogP3 * (q11EdgeS000G007082P04LogY ^ 2)) = N3.frac (790730877189458684341909692810876750757746042621393912900733407984844030473785307102555841) (544489554457027427562488954704214848290880544239129522591482866827585865725598273258215169699521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (544489554457027427562488954704214848290880544239129522591482866827585865725598273258215169699521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (544489554457027427562488954704214848290880544239129522591482866827585865725598273258215169699521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (790730877189458684341909692810876750757746042621393912900733407984844030473785307102555841 : Int) * 544489554457027427562488954704214848290880544239129522591482866827585865725598273258215169699521 = (790730877189458684341909692810876750757746042621393912900733407984844030473785307102555841 : Int) * 544489554457027427562488954704214848290880544239129522591482866827585865725598273258215169699521 := rfl
  have hBridge19 : (q11EdgeS000G007082P04LogP3 * (q11EdgeS000G007082P04LogY ^ 2)) = q11EdgeS000G007082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P04LogY ^ 2) 3 q11EdgeS000G007082P04LogP3 q11EdgeS000G007082P04LogP4 q11EdgeS000G007082P04LogP3_exact hBridge19
theorem q11EdgeS000G007082P04LogP5_exact : (q11EdgeS000G007082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P04LogP5 := by
  have hBridge1 : q11EdgeS000G007082P04LogP5 = N3.frac (23579569529985789859425138848088435939520473799715675823059070404414022885359945295506386678200765209430051422449) (467721076716786277722436395509966092189694900082025841995564585202592646649587319593845881101551673265368262108421980401) := rfl
  have hBridge2 : q11EdgeS000G007082P04LogP4 = N3.frac (790730877189458684341909692810876750757746042621393912900733407984844030473785307102555841) (544489554457027427562488954704214848290880544239129522591482866827585865725598273258215169699521) := rfl
  have hBridge3 : q11EdgeS000G007082P04LogY = N3.frac (-172684591367) (926827036409) := rfl
  have hInt4 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172684591367 : Int) * (-172684591367 : Int) * (859008355418689811615281 : Int) = (29819968095587770928689 : Int) * 926827036409 * 926827036409 := rfl
  have hBridge8 : (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) = N3.frac (29819968095587770928689) (859008355418689811615281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P04LogY ^ 2) = (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) := pow_two q11EdgeS000G007082P04LogY
  have hBridge10 : (q11EdgeS000G007082P04LogY ^ 2) = N3.frac (29819968095587770928689) (859008355418689811615281) := hBridge9.trans hBridge8
  have hInt11 : (544489554457027427562488954704214848290880544239129522591482866827585865725598273258215169699521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (467721076716786277722436395509966092189694900082025841995564585202592646649587319593845881101551673265368262108421980401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (790730877189458684341909692810876750757746042621393912900733407984844030473785307102555841 : Int) * (29819968095587770928689 : Int) * (467721076716786277722436395509966092189694900082025841995564585202592646649587319593845881101551673265368262108421980401 : Int) = (23579569529985789859425138848088435939520473799715675823059070404414022885359945295506386678200765209430051422449 : Int) * 544489554457027427562488954704214848290880544239129522591482866827585865725598273258215169699521 * 859008355418689811615281 := rfl
  have hBridge15 : (q11EdgeS000G007082P04LogP4 * (q11EdgeS000G007082P04LogY ^ 2)) = N3.frac (23579569529985789859425138848088435939520473799715675823059070404414022885359945295506386678200765209430051422449) (467721076716786277722436395509966092189694900082025841995564585202592646649587319593845881101551673265368262108421980401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (467721076716786277722436395509966092189694900082025841995564585202592646649587319593845881101551673265368262108421980401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (467721076716786277722436395509966092189694900082025841995564585202592646649587319593845881101551673265368262108421980401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23579569529985789859425138848088435939520473799715675823059070404414022885359945295506386678200765209430051422449 : Int) * 467721076716786277722436395509966092189694900082025841995564585202592646649587319593845881101551673265368262108421980401 = (23579569529985789859425138848088435939520473799715675823059070404414022885359945295506386678200765209430051422449 : Int) * 467721076716786277722436395509966092189694900082025841995564585202592646649587319593845881101551673265368262108421980401 := rfl
  have hBridge19 : (q11EdgeS000G007082P04LogP4 * (q11EdgeS000G007082P04LogY ^ 2)) = q11EdgeS000G007082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P04LogY ^ 2) 4 q11EdgeS000G007082P04LogP4 q11EdgeS000G007082P04LogP5 q11EdgeS000G007082P04LogP4_exact hBridge19
theorem q11EdgeS000G007082P04LogP6_exact : (q11EdgeS000G007082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P04LogP6 := by
  have hBridge1 : q11EdgeS000G007082P04LogP6 = N3.frac (703142011091869784892158770429589724075365589991378306237572520122655603864540876339128312041061875986166928110375689669612874192739361) (401776312905145430811970873649526741596575503692429764631674803730744192239198150316910722740518155107739698759219002616067960515672378734107681) := rfl
  have hBridge2 : q11EdgeS000G007082P04LogP5 = N3.frac (23579569529985789859425138848088435939520473799715675823059070404414022885359945295506386678200765209430051422449) (467721076716786277722436395509966092189694900082025841995564585202592646649587319593845881101551673265368262108421980401) := rfl
  have hBridge3 : q11EdgeS000G007082P04LogY = N3.frac (-172684591367) (926827036409) := rfl
  have hInt4 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172684591367 : Int) * (-172684591367 : Int) * (859008355418689811615281 : Int) = (29819968095587770928689 : Int) * 926827036409 * 926827036409 := rfl
  have hBridge8 : (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) = N3.frac (29819968095587770928689) (859008355418689811615281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P04LogY ^ 2) = (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) := pow_two q11EdgeS000G007082P04LogY
  have hBridge10 : (q11EdgeS000G007082P04LogY ^ 2) = N3.frac (29819968095587770928689) (859008355418689811615281) := hBridge9.trans hBridge8
  have hInt11 : (467721076716786277722436395509966092189694900082025841995564585202592646649587319593845881101551673265368262108421980401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (401776312905145430811970873649526741596575503692429764631674803730744192239198150316910722740518155107739698759219002616067960515672378734107681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23579569529985789859425138848088435939520473799715675823059070404414022885359945295506386678200765209430051422449 : Int) * (29819968095587770928689 : Int) * (401776312905145430811970873649526741596575503692429764631674803730744192239198150316910722740518155107739698759219002616067960515672378734107681 : Int) = (703142011091869784892158770429589724075365589991378306237572520122655603864540876339128312041061875986166928110375689669612874192739361 : Int) * 467721076716786277722436395509966092189694900082025841995564585202592646649587319593845881101551673265368262108421980401 * 859008355418689811615281 := rfl
  have hBridge15 : (q11EdgeS000G007082P04LogP5 * (q11EdgeS000G007082P04LogY ^ 2)) = N3.frac (703142011091869784892158770429589724075365589991378306237572520122655603864540876339128312041061875986166928110375689669612874192739361) (401776312905145430811970873649526741596575503692429764631674803730744192239198150316910722740518155107739698759219002616067960515672378734107681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (401776312905145430811970873649526741596575503692429764631674803730744192239198150316910722740518155107739698759219002616067960515672378734107681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (401776312905145430811970873649526741596575503692429764631674803730744192239198150316910722740518155107739698759219002616067960515672378734107681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (703142011091869784892158770429589724075365589991378306237572520122655603864540876339128312041061875986166928110375689669612874192739361 : Int) * 401776312905145430811970873649526741596575503692429764631674803730744192239198150316910722740518155107739698759219002616067960515672378734107681 = (703142011091869784892158770429589724075365589991378306237572520122655603864540876339128312041061875986166928110375689669612874192739361 : Int) * 401776312905145430811970873649526741596575503692429764631674803730744192239198150316910722740518155107739698759219002616067960515672378734107681 := rfl
  have hBridge19 : (q11EdgeS000G007082P04LogP5 * (q11EdgeS000G007082P04LogY ^ 2)) = q11EdgeS000G007082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P04LogY ^ 2) 5 q11EdgeS000G007082P04LogP5 q11EdgeS000G007082P04LogP6 q11EdgeS000G007082P04LogP5_exact hBridge19
def q11EdgeS000G007082P04LogPositive : QI := ⟨((1109686777059 : Rat) / 1099511627776), ((1109686778547 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082P04LogPositive_exact : logPos q11EdgeS000G007082P04LogArgument q11EdgeS000G007082P04LogK = q11EdgeS000G007082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G007082P04LogArgument q11EdgeS000G007082P04LogK q11EdgeS000G007082P04LogDown q11EdgeS000G007082P04LogUp q11EdgeS000G007082P04LogY q11EdgeS000G007082P04LogH0 q11EdgeS000G007082P04LogP6 q11EdgeS000G007082P04LogPositive
    q11EdgeS000G007082P04LogDown_exact q11EdgeS000G007082P04LogUp_exact q11EdgeS000G007082P04LogY_exact q11EdgeS000G007082P04LogH0_exact q11EdgeS000G007082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P04LogDown = N3.frac (377071222521) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G007082P04LogUp = N3.frac (754142445043) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G007082P04LogY = N3.frac (-172684591367) (926827036409) := rfl
  have hBridge7 : q11EdgeS000G007082P04LogH0 = N3.frac (1639807435621110848648857824607406842334803423107393200634396850302443565843106598753944793519247331141463440272082760756908) (1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465) := rfl
  have hBridge8 : q11EdgeS000G007082P04LogP6 = N3.frac (703142011091869784892158770429589724075365589991378306237572520122655603864540876339128312041061875986166928110375689669612874192739361) (401776312905145430811970873649526741596575503692429764631674803730744192239198150316910722740518155107739698759219002616067960515672378734107681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (377071222521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377071222520 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G007082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926827036409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926827036408 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-172684591367 : Int) * 1 < (0 : Int) * 926827036409 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172684591366 rfl
  have hBridge16 : q11EdgeS000G007082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G007082P04LogY) = N3.frac (172684591367) (926827036409) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-172684591367) (926827036409))
  have hInt18 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1502065509019078857098290154585444663708199436725986449134857495925347510336712338978834350332387323844070125667405717183574417070331185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-172684591367 : Int) * (1639807435621110848648857824607406842334803423107393200634396850302443565843106598753944793519247331141463440272082760756908 : Int) * (1502065509019078857098290154585444663708199436725986449134857495925347510336712338978834350332387323844070125667405717183574417070331185 : Int) = (-283169476940799686737538597513610607770105325321573000208145065258989337529195221839646188048148415227568947853754622839311881602413236 : Int) * 926827036409 * 1620653530823664452308242110442032509437292828784219542514631287726983520640820062392675978016876547864501028205682162089465 := rfl
  have hBridge22 : (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogH0) = N3.frac (-283169476940799686737538597513610607770105325321573000208145065258989337529195221839646188048148415227568947853754622839311881602413236) (1502065509019078857098290154585444663708199436725986449134857495925347510336712338978834350332387323844070125667405717183574417070331185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1502065509019078857098290154585444663708199436725986449134857495925347510336712338978834350332387323844070125667405717183574417070331185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1502065509019078857098290154585444663708199436725986449134857495925347510336712338978834350332387323844070125667405717183574417070331185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-283169476940799686737538597513610607770105325321573000208145065258989337529195221839646188048148415227568947853754622839311881602413236 : Int) * (1502065509019078857098290154585444663708199436725986449134857495925347510336712338978834350332387323844070125667405717183574417070331185 : Int) = (-566338953881599373475077195027221215540210650643146000416290130517978675058390443679292376096296830455137895707509245678623763204826472 : Int) * 1 * 1502065509019078857098290154585444663708199436725986449134857495925347510336712338978834350332387323844070125667405717183574417070331185 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogH0)) = N3.frac (-566338953881599373475077195027221215540210650643146000416290130517978675058390443679292376096296830455137895707509245678623763204826472) (1502065509019078857098290154585444663708199436725986449134857495925347510336712338978834350332387323844070125667405717183574417070331185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (401776312905145430811970873649526741596575503692429764631674803730744192239198150316910722740518155107739698759219002616067960515672378734107681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (372377149389211000766606519345017460039348419150461115401956563792002376493144599300736869313828724403566571099605362662047085889277458180112456988313557529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172684591367 : Int) * (703142011091869784892158770429589724075365589991378306237572520122655603864540876339128312041061875986166928110375689669612874192739361 : Int) * (372377149389211000766606519345017460039348419150461115401956563792002376493144599300736869313828724403566571099605362662047085889277458180112456988313557529 : Int) = (121421790858370115300076627434118864547416788818794027865743797859409167672220867251690451477791235779433666125389891443447902417055576552621696487 : Int) * 926827036409 * 401776312905145430811970873649526741596575503692429764631674803730744192239198150316910722740518155107739698759219002616067960515672378734107681 := rfl
  have hBridge32 : ((-q11EdgeS000G007082P04LogY) * q11EdgeS000G007082P04LogP6) = N3.frac (121421790858370115300076627434118864547416788818794027865743797859409167672220867251690451477791235779433666125389891443447902417055576552621696487) (372377149389211000766606519345017460039348419150461115401956563792002376493144599300736869313828724403566571099605362662047085889277458180112456988313557529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (926827036409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-172684591367 : Int) * (-172684591367 : Int) * (859008355418689811615281 : Int) = (29819968095587770928689 : Int) * 926827036409 * 926827036409 := rfl
  have hBridge37 : (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) = N3.frac (29819968095587770928689) (859008355418689811615281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G007082P04LogY ^ 2) = (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogY) := pow_two q11EdgeS000G007082P04LogY
  have hBridge39 : (q11EdgeS000G007082P04LogY ^ 2) = N3.frac (29819968095587770928689) (859008355418689811615281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 859008355418689811615281 - (29819968095587770928689 : Int) * 1) * (859008355418689811615281 : Int) = (829188387323102040686592 : Int) * 1 * 859008355418689811615281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G007082P04LogY ^ 2)) = N3.frac (829188387323102040686592) (859008355418689811615281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (372377149389211000766606519345017460039348419150461115401956563792002376493144599300736869313828724403566571099605362662047085889277458180112456988313557529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (859008355418689811615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (359450296414771827114615772974441250934851685016303633483332537636246797875248449460879054408843305216778067441448087176037286648463075228192828431246819328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (829188387323102040686592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (121421790858370115300076627434118864547416788818794027865743797859409167672220867251690451477791235779433666125389891443447902417055576552621696487 : Int) * 859008355418689811615281 * (359450296414771827114615772974441250934851685016303633483332537636246797875248449460879054408843305216778067441448087176037286648463075228192828431246819328 : Int) = (121421790858370115300076627434118864547416788818794027865743797859409167672220867251690451477791235779433666125389891443447902417055576552621696487 : Int) * 372377149389211000766606519345017460039348419150461115401956563792002376493144599300736869313828724403566571099605362662047085889277458180112456988313557529 * (829188387323102040686592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G007082P04LogY) * q11EdgeS000G007082P04LogP6) / ((1 : Rat) - (q11EdgeS000G007082P04LogY ^ 2))) = N3.frac (121421790858370115300076627434118864547416788818794027865743797859409167672220867251690451477791235779433666125389891443447902417055576552621696487) (359450296414771827114615772974441250934851685016303633483332537636246797875248449460879054408843305216778067441448087176037286648463075228192828431246819328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (359450296414771827114615772974441250934851685016303633483332537636246797875248449460879054408843305216778067441448087176037286648463075228192828431246819328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (179725148207385913557307886487220625467425842508151816741666268818123398937624224730439527204421652608389033720724043588018643324231537614096414215623409664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (121421790858370115300076627434118864547416788818794027865743797859409167672220867251690451477791235779433666125389891443447902417055576552621696487 : Int) * (179725148207385913557307886487220625467425842508151816741666268818123398937624224730439527204421652608389033720724043588018643324231537614096414215623409664 : Int) = (121421790858370115300076627434118864547416788818794027865743797859409167672220867251690451477791235779433666125389891443447902417055576552621696487 : Int) * 1 * 359450296414771827114615772974441250934851685016303633483332537636246797875248449460879054408843305216778067441448087176037286648463075228192828431246819328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G007082P04LogY) * q11EdgeS000G007082P04LogP6) / ((1 : Rat) - (q11EdgeS000G007082P04LogY ^ 2)))) = N3.frac (121421790858370115300076627434118864547416788818794027865743797859409167672220867251690451477791235779433666125389891443447902417055576552621696487) (179725148207385913557307886487220625467425842508151816741666268818123398937624224730439527204421652608389033720724043588018643324231537614096414215623409664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G007082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G007082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G007082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G007082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((754142445043 : Int) * 549755813888 - (377071222521 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G007082P04LogUp - q11EdgeS000G007082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754142445042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (377071222521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (754142445042 : Int) = (1 : Int) * 1099511627776 * (377071222521 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G007082P04LogUp - q11EdgeS000G007082P04LogDown) / q11EdgeS000G007082P04LogDown) = N3.frac (1) (754142445042) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1502065509019078857098290154585444663708199436725986449134857495925347510336712338978834350332387323844070125667405717183574417070331185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (179725148207385913557307886487220625467425842508151816741666268818123398937624224730439527204421652608389033720724043588018643324231537614096414215623409664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-566338953881599373475077195027221215540210650643146000416290130517978675058390443679292376096296830455137895707509245678623763204826472 : Int) * 179725148207385913557307886487220625467425842508151816741666268818123398937624224730439527204421652608389033720724043588018643324231537614096414215623409664 - (121421790858370115300076627434118864547416788818794027865743797859409167672220867251690451477791235779433666125389891443447902417055576552621696487 : Int) * 1502065509019078857098290154585444663708199436725986449134857495925347510336712338978834350332387323844070125667405717183574417070331185) * (29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560 : Int) = (-11180992492590215615237362241205509924480561098120493411372372637060710008519430349038106824425605672362261547858498510977481547190683023231186363933320326627 : Int) * 1502065509019078857098290154585444663708199436725986449134857495925347510336712338978834350332387323844070125667405717183574417070331185 * 179725148207385913557307886487220625467425842508151816741666268818123398937624224730439527204421652608389033720724043588018643324231537614096414215623409664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P04LogY) * q11EdgeS000G007082P04LogP6) / ((1 : Rat) - (q11EdgeS000G007082P04LogY ^ 2))))) = N3.frac (-11180992492590215615237362241205509924480561098120493411372372637060710008519430349038106824425605672362261547858498510977481547190683023231186363933320326627) (29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G007082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2828087754651897023864345671691074676716352845558648086774342952250515062781142910053493689415890949285906845466562957002933134889431353218642077024256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11180992492590215615237362241205509924480561098120493411372372637060710008519430349038106824425605672362261547858498510977481547190683023231186363933320326627 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560) * (2828087754651897023864345671691074676716352845558648086774342952250515062781142910053493689415890949285906845466562957002933134889431353218642077024256000000000000000000000 : Int) = (2854259569814698838631019759391626416694315367813637932641783007317185873172616622035400458276864717263904379518519364836416383126943807728717358191768210094723925586015629 : Int) * 29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P04LogY) * q11EdgeS000G007082P04LogP6) / ((1 : Rat) - (q11EdgeS000G007082P04LogY ^ 2))))) + ((q11EdgeS000G007082P04LogK : Rat) * L2.lo)) = N3.frac (2854259569814698838631019759391626416694315367813637932641783007317185873172616622035400458276864717263904379518519364836416383126943807728717358191768210094723925586015629) (2828087754651897023864345671691074676716352845558648086774342952250515062781142910053493689415890949285906845466562957002933134889431353218642077024256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1502065509019078857098290154585444663708199436725986449134857495925347510336712338978834350332387323844070125667405717183574417070331185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (179725148207385913557307886487220625467425842508151816741666268818123398937624224730439527204421652608389033720724043588018643324231537614096414215623409664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-566338953881599373475077195027221215540210650643146000416290130517978675058390443679292376096296830455137895707509245678623763204826472 : Int) * 179725148207385913557307886487220625467425842508151816741666268818123398937624224730439527204421652608389033720724043588018643324231537614096414215623409664 + (121421790858370115300076627434118864547416788818794027865743797859409167672220867251690451477791235779433666125389891443447902417055576552621696487 : Int) * 1502065509019078857098290154585444663708199436725986449134857495925347510336712338978834350332387323844070125667405717183574417070331185) * (29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560 : Int) = (-11180992452521024631975224192180222871221335797472953101170343441365256714914405017205220631367756684691153740645388689598817370852875225602846101568160485917 : Int) * 1502065509019078857098290154585444663708199436725986449134857495925347510336712338978834350332387323844070125667405717183574417070331185 * 179725148207385913557307886487220625467425842508151816741666268818123398937624224730439527204421652608389033720724043588018643324231537614096414215623409664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P04LogY) * q11EdgeS000G007082P04LogP6) / ((1 : Rat) - (q11EdgeS000G007082P04LogY ^ 2))))) = N3.frac (-11180992452521024631975224192180222871221335797472953101170343441365256714914405017205220631367756684691153740645388689598817370852875225602846101568160485917) (29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754142445042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11180992452521024631975224192180222871221335797472953101170343441365256714914405017205220631367756684691153740645388689598817370852875225602846101568160485917 : Int) * 754142445042 + (1 : Int) * 29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560) * (29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560 : Int) = (-11180992452481702286907420539722883664080988251456987023195280687156504681764722299860725689232449959687700725571771975277920653269839020804678716751618462237 : Int) * 29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560 * 754142445042 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P04LogY) * q11EdgeS000G007082P04LogP6) / ((1 : Rat) - (q11EdgeS000G007082P04LogY ^ 2))))) + ((q11EdgeS000G007082P04LogUp - q11EdgeS000G007082P04LogDown) / q11EdgeS000G007082P04LogDown)) = N3.frac (-11180992452481702286907420539722883664080988251456987023195280687156504681764722299860725689232449959687700725571771975277920653269839020804678716751618462237) (29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G007082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2828087754651897023864345671691074676716352845558648086774342952250515062781142910053493689415890949285906845466562957002933134889431353218642077024256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11180992452481702286907420539722883664080988251456987023195280687156504681764722299860725689232449959687700725571771975277920653269839020804678716751618462237 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560) * (2828087754651897023864345671691074676716352845558648086774342952250515062781142910053493689415890949285906845466562957002933134889431353218642077024256000000000000000000000 : Int) = (2854259573639744741683278346312466070841795803109151962581562525247397457862658919197204834577921741917873750004224328621619294031702541173937714129601831291723648704907891 : Int) * 29654649454218675736955801270391403202125264013845049762374934354990360824707997080522521988729572680384190563919467192023076148498203706325908345577862594560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P04LogY) * q11EdgeS000G007082P04LogP6) / ((1 : Rat) - (q11EdgeS000G007082P04LogY ^ 2))))) + ((q11EdgeS000G007082P04LogUp - q11EdgeS000G007082P04LogDown) / q11EdgeS000G007082P04LogDown)) + ((q11EdgeS000G007082P04LogK : Rat) * L2.hi)) = N3.frac (2854259573639744741683278346312466070841795803109151962581562525247397457862658919197204834577921741917873750004224328621619294031702541173937714129601831291723648704907891) (2828087754651897023864345671691074676716352845558648086774342952250515062781142910053493689415890949285906845466562957002933134889431353218642077024256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2828087754651897023864345671691074676716352845558648086774342952250515062781142910053493689415890949285906845466562957002933134889431353218642077024256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109686777059 : Int) * 2828087754651897023864345671691074676716352845558648086774342952250515062781142910053493689415890949285906845466562957002933134889431353218642077024256000000000000000000000 ≤ (2854259569814698838631019759391626416694315367813637932641783007317185873172616622035400458276864717263904379518519364836416383126943807728717358191768210094723925586015629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2497491882029529054741832582188812761645423753469084191070367361236070585587966685096729588491528417726689061964128909288062205465639316525238637596754570412738943966511104 rfl
  have hInt115 : (2854259569814698838631019759391626416694315367813637932641783007317185873172616622035400458276864717263904379518519364836416383126943807728717358191768210094723925586015629 : Int) * 1099511627776 < ((1109686777059 : Int)+1) * 2828087754651897023864345671691074676716352845558648086774342952250515062781142910053493689415890949285906845466562957002933134889431353218642077024256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330595872622367969122513089502261915070929092089563895703975591014444477193176224956764100924362531559217783502434047714870929423792036693403439427501429587261056033488895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P04LogY) * q11EdgeS000G007082P04LogP6) / ((1 : Rat) - (q11EdgeS000G007082P04LogY ^ 2))))) + ((q11EdgeS000G007082P04LogK : Rat) * L2.lo))) = N3.frac (1109686777059) 1099511627776 := root129_rdn_cert (1109686777059 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2828087754651897023864345671691074676716352845558648086774342952250515062781142910053493689415890949285906845466562957002933134889431353218642077024256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109686778547 : Int)-1) * 2828087754651897023864345671691074676716352845558648086774342952250515062781142910053493689415890949285906845466562957002933134889431353218642077024256000000000000000000000 < (2854259573639744741683278346312466070841795803109151962581562525247397457862658919197204834577921741917873750004224328621619294031702541173937714129601831291723648704907891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2813447897567380267065810565945851465312417057491956171613915215361058800694294075607260433746912511966686323536594837271266539787543164622022007901825704287269513557180415 rfl
  have hInt119 : (2854259573639744741683278346312466070841795803109151962581562525247397457862658919197204834577921741917873750004224328621619294031702541173937714129601831291723648704907891 : Int) * 1099511627776 ≤ (1109686778547 : Int) * 2828087754651897023864345671691074676716352845558648086774342952250515062781142910053493689415890949285906845466562957002933134889431353218642077024256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14639857084516756798535105745223211403935788066691915160427736889456262086848834446233255668978437319220521929968119731666595101888188596620069122430295712730486442819584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P04LogY) * q11EdgeS000G007082P04LogP6) / ((1 : Rat) - (q11EdgeS000G007082P04LogY ^ 2))))) + ((q11EdgeS000G007082P04LogUp - q11EdgeS000G007082P04LogDown) / q11EdgeS000G007082P04LogDown)) + ((q11EdgeS000G007082P04LogK : Rat) * L2.hi))) = N3.frac (1109686778547) 1099511627776 := root129_rup_cert (1109686778547 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G007082P04LogPositive.lo = N3.frac (1109686777059) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G007082P04LogPositive.hi = N3.frac (1109686778547) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109686777059 : Int) * 1099511627776 = (1109686777059 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P04LogY) * q11EdgeS000G007082P04LogP6) / ((1 : Rat) - (q11EdgeS000G007082P04LogY ^ 2))))) + ((q11EdgeS000G007082P04LogK : Rat) * L2.lo))) = q11EdgeS000G007082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109686778547 : Int) * 1099511627776 = (1109686778547 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G007082P04LogY * q11EdgeS000G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P04LogY) * q11EdgeS000G007082P04LogP6) / ((1 : Rat) - (q11EdgeS000G007082P04LogY ^ 2))))) + ((q11EdgeS000G007082P04LogUp - q11EdgeS000G007082P04LogDown) / q11EdgeS000G007082P04LogDown)) + ((q11EdgeS000G007082P04LogK : Rat) * L2.hi))) = q11EdgeS000G007082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G007082P04LogValue : QI := ⟨((1109686777059 : Rat) / 1099511627776), ((1109686778547 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082P04LogValue_exact : logI q11EdgeS000G007082P04LogArgument = q11EdgeS000G007082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G007082P04LogArgument q11EdgeS000G007082P04LogK q11EdgeS000G007082P04LogPositive q11EdgeS000G007082P04LogValue q11EdgeS000G007082P04LogK_exact q11EdgeS000G007082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P04LogArgument = N3.frac (68593395258569433305630901328448588072515561) (25001654585010863733774739594080414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001654585010863733774739594080414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001654585010863733774739594080414024999999 rfl
  have hInt7 : (0 : Int) * 25001654585010863733774739594080414025000000 < (68593395258569433305630901328448588072515561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68593395258569433305630901328448588072515560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G007082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P04LogPositive.lo = N3.frac (1109686777059) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G007082P04LogPositive.hi = N3.frac (1109686778547) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G007082P04LogValue.lo = N3.frac (1109686777059) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G007082P04LogValue.hi = N3.frac (1109686778547) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1109686777059 : Int) * 1099511627776 = (1109686777059 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G007082P04LogPositive.lo = q11EdgeS000G007082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109686778547 : Int) * 1099511627776 = (1109686778547 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G007082P04LogPositive.hi = q11EdgeS000G007082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G007082P04AtanMagnitude : Rat := ((8281851056721674430419 : Rat) / 65866021950000000000)
def q11EdgeS000G007082P04AtanReduced : Rat := ((65866021950000000000 : Rat) / 8281851056721674430419)
def q11EdgeS000G007082P04AtanRatio : Rat := ((65866021950000000000 : Rat) / 8281851056721674430419)
def q11EdgeS000G007082P04AtanDown : Rat := ((8744477111 : Rat) / 1099511627776)
def q11EdgeS000G007082P04AtanUp : Rat := ((1093059639 : Rat) / 137438953472)
def q11EdgeS000G007082P04AtanIndex : Nat := 0
theorem q11EdgeS000G007082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G007082P04AtanArgument = q11EdgeS000G007082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G007082P04AtanArgument = N3.frac (8281851056721674430419) (65866021950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt5 : (0 : Int) * 65866021950000000000 ≤ (8281851056721674430419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281851056721674430419 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G007082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G007082P04AtanMagnitude = N3.frac (8281851056721674430419) (65866021950000000000) := rfl
  have hInt8 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8281851056721674430419 : Int) * 65866021950000000000 = (8281851056721674430419 : Int) * 65866021950000000000 := rfl
  have hBridge11 : q11EdgeS000G007082P04AtanArgument = q11EdgeS000G007082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G007082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G007082P04AtanMagnitude = q11EdgeS000G007082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G007082P04AtanMagnitude = N3.frac (8281851056721674430419) (65866021950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt5 : (1 : Int) * 65866021950000000000 < (8281851056721674430419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8215985034771674430418 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G007082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8281851056721674430419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8281851056721674430419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 65866021950000000000 * (8281851056721674430419 : Int) = (65866021950000000000 : Int) * 1 * (8281851056721674430419 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G007082P04AtanMagnitude) = N3.frac (65866021950000000000) (8281851056721674430419) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G007082P04AtanReduced = N3.frac (65866021950000000000) (8281851056721674430419) := rfl
  have hInt14 : (8281851056721674430419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8281851056721674430419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (65866021950000000000 : Int) * 8281851056721674430419 = (65866021950000000000 : Int) * 8281851056721674430419 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G007082P04AtanMagnitude) = q11EdgeS000G007082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G007082P04AtanIndex_exact : atIdx q11EdgeS000G007082P04AtanReduced = q11EdgeS000G007082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G007082P04AtanReduced = N3.frac (65866021950000000000) (8281851056721674430419) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8281851056721674430419 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8281851056721674430418 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (65866021950000000000 : Int) * 8 < (1 : Int) * 8281851056721674430419 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7754922881121674430418 rfl
  have hBridge13 : q11EdgeS000G007082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G007082P04AtanIndex]
theorem q11EdgeS000G007082P04AtanRatio_exact : (q11EdgeS000G007082P04AtanReduced - (q11EdgeS000G007082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G007082P04AtanReduced * ((q11EdgeS000G007082P04AtanIndex : Rat) / 4)) = q11EdgeS000G007082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G007082P04AtanReduced = N3.frac (65866021950000000000) (8281851056721674430419) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G007082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G007082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G007082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G007082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8281851056721674430419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8281851056721674430419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((65866021950000000000 : Int) * 1 - (0 : Int) * 8281851056721674430419) * (8281851056721674430419 : Int) = (65866021950000000000 : Int) * 8281851056721674430419 * 1 := rfl
  have hBridge16 : (q11EdgeS000G007082P04AtanReduced - ((q11EdgeS000G007082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (65866021950000000000) (8281851056721674430419) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8281851056721674430419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65866021950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8281851056721674430419 * 1 := rfl
  have hBridge22 : (q11EdgeS000G007082P04AtanReduced * ((q11EdgeS000G007082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G007082P04AtanReduced * ((q11EdgeS000G007082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8281851056721674430419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8281851056721674430419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (65866021950000000000 : Int) * 1 * (8281851056721674430419 : Int) = (65866021950000000000 : Int) * 8281851056721674430419 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P04AtanReduced - ((q11EdgeS000G007082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P04AtanReduced * ((q11EdgeS000G007082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (65866021950000000000) (8281851056721674430419) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G007082P04AtanRatio = N3.frac (65866021950000000000) (8281851056721674430419) := rfl
  have hInt35 : (8281851056721674430419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8281851056721674430419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (65866021950000000000 : Int) * 8281851056721674430419 = (65866021950000000000 : Int) * 8281851056721674430419 := rfl
  have hBridge38 : ((q11EdgeS000G007082P04AtanReduced - ((q11EdgeS000G007082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P04AtanReduced * ((q11EdgeS000G007082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G007082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G007082P04AtanDown_exact : rdn q11EdgeS000G007082P04AtanRatio = q11EdgeS000G007082P04AtanDown := by
  have hBridge1 : q11EdgeS000G007082P04AtanRatio = N3.frac (65866021950000000000) (8281851056721674430419) := rfl
  have hInt2 : 0 < (8281851056721674430419 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8744477111 : Int) * 8281851056721674430419 ≤ (65866021950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7160400928807092360491 rfl
  have hInt4 : (65866021950000000000 : Int) * 1099511627776 < ((8744477111 : Int)+1) * 8281851056721674430419 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1121450127914582069927 rfl
  have hBridge5 : (rdn q11EdgeS000G007082P04AtanRatio) = N3.frac (8744477111) 1099511627776 := root129_rdn_cert (8744477111 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P04AtanDown = N3.frac (8744477111) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8744477111 : Int) * 1099511627776 = (8744477111 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G007082P04AtanRatio) = q11EdgeS000G007082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G007082P04AtanUp_exact : rup q11EdgeS000G007082P04AtanRatio = q11EdgeS000G007082P04AtanUp := by
  have hBridge1 : q11EdgeS000G007082P04AtanRatio = N3.frac (65866021950000000000) (8281851056721674430419) := rfl
  have hInt2 : 0 < (8281851056721674430419 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8744477112 : Int)-1) * 8281851056721674430419 < (65866021950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7160400928807092360490 rfl
  have hInt4 : (65866021950000000000 : Int) * 1099511627776 ≤ (8744477112 : Int) * 8281851056721674430419 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1121450127914582069928 rfl
  have hBridge5 : (rup q11EdgeS000G007082P04AtanRatio) = N3.frac (8744477112) 1099511627776 := root129_rup_cert (8744477112 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P04AtanUp = N3.frac (1093059639) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8744477112 : Int) * 137438953472 = (1093059639 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G007082P04AtanRatio) = q11EdgeS000G007082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G007082P04AtanH0 : Rat := ((8947307188431934100537788063956411680999639131192510845526345084040260308122073652788920212861808494489218047014344230916373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G007082P04AtanH1 : Rat := ((2466971403982171808666625231976773559679794926501105717885896625932148406263988841548939165550424827 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G007082P04AtanH2 : Rat := ((1224369699883374763319671482820220550519125310147173023599081592678946440693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G007082P04AtanH3 : Rat := ((144681544462725297532291407565429525104816165658015 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G007082P04AtanH4 : Rat := ((13297495822841417695611047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G007082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P04AtanP1 : Rat := ((76465879944802906321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G007082P04AtanP2 : Rat := ((5847030795733011319832374110608301755041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G007082P04AtanP3 : Rat := ((447098354860085849044870999563326144644533761431901812514161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G007082P04AtanP4 : Rat := ((34187769126250211545824276920377352139884279958826197982455411802205960768911681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G007082P04AtanP5 : Rat := ((2614197849588488030899956755391914148999628235122845282675885711301072567753423694530463072965635601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G007082P04AtanP6 : Rat := ((199896938918595251553056259821432300583291319030057228813411226553178359436142314319660243441845285832059479383825533921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G007082P04AtanH6_exact : hsum (-q11EdgeS000G007082P04AtanDown ^ 2) 6 0 = q11EdgeS000G007082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G007082P04AtanDown = N3.frac (8744477111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8744477111 : Int) * (8744477111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76465879944802906321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P04AtanDown ^ 2) = (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) := pow_two q11EdgeS000G007082P04AtanDown
  have hBridge8 : (q11EdgeS000G007082P04AtanDown ^ 2) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P04AtanDown ^ 2)) = N3.frac (-76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G007082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G007082P04AtanH5_exact : hsum (-q11EdgeS000G007082P04AtanDown ^ 2) 5 1 = q11EdgeS000G007082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G007082P04AtanDown = N3.frac (8744477111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8744477111 : Int) * (8744477111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76465879944802906321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P04AtanDown ^ 2) = (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) := pow_two q11EdgeS000G007082P04AtanDown
  have hBridge8 : (q11EdgeS000G007082P04AtanDown ^ 2) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P04AtanDown ^ 2)) = N3.frac (-76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-76465879944802906321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH6)) = q11EdgeS000G007082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P04AtanDown ^ 2) 5 0 q11EdgeS000G007082P04AtanH6 q11EdgeS000G007082P04AtanH5 q11EdgeS000G007082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b04856bb19fa82f2 : q11EdgeS000G007082P04AtanH4 = N3.frac (13297495822841417695611047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P04AtanH4_exact : hsum (-q11EdgeS000G007082P04AtanDown ^ 2) 4 2 = q11EdgeS000G007082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G007082P04AtanDown = N3.frac (8744477111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8744477111 : Int) * (8744477111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76465879944802906321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P04AtanDown ^ 2) = (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) := pow_two q11EdgeS000G007082P04AtanDown
  have hBridge8 : (q11EdgeS000G007082P04AtanDown ^ 2) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P04AtanDown ^ 2)) = N3.frac (-76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P04AtanH4 = N3.frac (13297495822841417695611047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b04856bb19fa82f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-76465879944802906321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-76465879944802906321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH5) = N3.frac (-76465879944802906321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-76465879944802906321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297495822841417695611047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH5)) = N3.frac (13297495822841417695611047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297495822841417695611047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297495822841417695611047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH5)) = q11EdgeS000G007082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P04AtanDown ^ 2) 4 1 q11EdgeS000G007082P04AtanH5 q11EdgeS000G007082P04AtanH4 q11EdgeS000G007082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8cef2b5af24afcf3 : q11EdgeS000G007082P04AtanH3 = N3.frac (144681544462725297532291407565429525104816165658015) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P04AtanH3_exact : hsum (-q11EdgeS000G007082P04AtanDown ^ 2) 3 3 = q11EdgeS000G007082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G007082P04AtanDown = N3.frac (8744477111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8744477111 : Int) * (8744477111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76465879944802906321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P04AtanDown ^ 2) = (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) := pow_two q11EdgeS000G007082P04AtanDown
  have hBridge8 : (q11EdgeS000G007082P04AtanDown ^ 2) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P04AtanDown ^ 2)) = N3.frac (-76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P04AtanH3 = N3.frac (144681544462725297532291407565429525104816165658015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8cef2b5af24afcf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P04AtanH4 = N3.frac (13297495822841417695611047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b04856bb19fa82f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-76465879944802906321 : Int) * (13297495822841417695611047 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1016804719155909981912981926070548731593728087 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH4) = N3.frac (-1016804719155909981912981926070548731593728087) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1016804719155909981912981926070548731593728087 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144681544462725297532291407565429525104816165658015 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH4)) = N3.frac (144681544462725297532291407565429525104816165658015) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144681544462725297532291407565429525104816165658015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144681544462725297532291407565429525104816165658015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH4)) = q11EdgeS000G007082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P04AtanDown ^ 2) 3 2 q11EdgeS000G007082P04AtanH4 q11EdgeS000G007082P04AtanH3 q11EdgeS000G007082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_53816ae3c876e1ae : q11EdgeS000G007082P04AtanH2 = N3.frac (1224369699883374763319671482820220550519125310147173023599081592678946440693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P04AtanH2_exact : hsum (-q11EdgeS000G007082P04AtanDown ^ 2) 2 4 = q11EdgeS000G007082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G007082P04AtanDown = N3.frac (8744477111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8744477111 : Int) * (8744477111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76465879944802906321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P04AtanDown ^ 2) = (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) := pow_two q11EdgeS000G007082P04AtanDown
  have hBridge8 : (q11EdgeS000G007082P04AtanDown ^ 2) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P04AtanDown ^ 2)) = N3.frac (-76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P04AtanH2 = N3.frac (1224369699883374763319671482820220550519125310147173023599081592678946440693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53816ae3c876e1ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P04AtanH3 = N3.frac (144681544462725297532291407565429525104816165658015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8cef2b5af24afcf3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-76465879944802906321 : Int) * (144681544462725297532291407565429525104816165658015 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-11063201609115416310737038924396189864206077526182875838300963367812815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH3) = N3.frac (-11063201609115416310737038924396189864206077526182875838300963367812815) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-11063201609115416310737038924396189864206077526182875838300963367812815 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224369699883374763319671482820220550519125310147173023599081592678946440693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH3)) = N3.frac (1224369699883374763319671482820220550519125310147173023599081592678946440693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224369699883374763319671482820220550519125310147173023599081592678946440693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224369699883374763319671482820220550519125310147173023599081592678946440693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH3)) = q11EdgeS000G007082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P04AtanDown ^ 2) 2 3 q11EdgeS000G007082P04AtanH3 q11EdgeS000G007082P04AtanH2 q11EdgeS000G007082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_563910d97f069a55 : q11EdgeS000G007082P04AtanH1 = N3.frac (2466971403982171808666625231976773559679794926501105717885896625932148406263988841548939165550424827) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P04AtanH1_exact : hsum (-q11EdgeS000G007082P04AtanDown ^ 2) 1 5 = q11EdgeS000G007082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G007082P04AtanDown = N3.frac (8744477111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8744477111 : Int) * (8744477111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76465879944802906321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P04AtanDown ^ 2) = (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) := pow_two q11EdgeS000G007082P04AtanDown
  have hBridge8 : (q11EdgeS000G007082P04AtanDown ^ 2) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P04AtanDown ^ 2)) = N3.frac (-76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P04AtanH1 = N3.frac (2466971403982171808666625231976773559679794926501105717885896625932148406263988841548939165550424827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_563910d97f069a55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P04AtanH2 = N3.frac (1224369699883374763319671482820220550519125310147173023599081592678946440693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53816ae3c876e1ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-76465879944802906321 : Int) * (1224369699883374763319671482820220550519125310147173023599081592678946440693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-93622506479336499624838649059132686328796820828231402936431102515377012650993727582044861320453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH2) = N3.frac (-93622506479336499624838649059132686328796820828231402936431102515377012650993727582044861320453) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-93622506479336499624838649059132686328796820828231402936431102515377012650993727582044861320453 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466971403982171808666625231976773559679794926501105717885896625932148406263988841548939165550424827 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH2)) = N3.frac (2466971403982171808666625231976773559679794926501105717885896625932148406263988841548939165550424827) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466971403982171808666625231976773559679794926501105717885896625932148406263988841548939165550424827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466971403982171808666625231976773559679794926501105717885896625932148406263988841548939165550424827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH2)) = q11EdgeS000G007082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P04AtanDown ^ 2) 1 4 q11EdgeS000G007082P04AtanH2 q11EdgeS000G007082P04AtanH1 q11EdgeS000G007082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_494eaf9dbe5a9bad : q11EdgeS000G007082P04AtanH0 = N3.frac (8947307188431934100537788063956411680999639131192510845526345084040260308122073652788920212861808494489218047014344230916373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P04AtanH0_exact : hsum (-q11EdgeS000G007082P04AtanDown ^ 2) 0 6 = q11EdgeS000G007082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G007082P04AtanDown = N3.frac (8744477111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8744477111 : Int) * (8744477111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76465879944802906321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P04AtanDown ^ 2) = (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) := pow_two q11EdgeS000G007082P04AtanDown
  have hBridge8 : (q11EdgeS000G007082P04AtanDown ^ 2) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P04AtanDown ^ 2)) = N3.frac (-76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P04AtanH0 = N3.frac (8947307188431934100537788063956411680999639131192510845526345084040260308122073652788920212861808494489218047014344230916373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_494eaf9dbe5a9bad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P04AtanH1 = N3.frac (2466971403982171808666625231976773559679794926501105717885896625932148406263988841548939165550424827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_563910d97f069a55
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-76465879944802906321 : Int) * (2466971403982171808666625231976773559679794926501105717885896625932148406263988841548939165550424827 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-188639139204162619971867034024463552791440960748626431889586373083702166281086602800936253869091436186443871225833631467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH1) = N3.frac (-188639139204162619971867034024463552791440960748626431889586373083702166281086602800936253869091436186443871225833631467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-188639139204162619971867034024463552791440960748626431889586373083702166281086602800936253869091436186443871225833631467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947307188431934100537788063956411680999639131192510845526345084040260308122073652788920212861808494489218047014344230916373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH1)) = N3.frac (8947307188431934100537788063956411680999639131192510845526345084040260308122073652788920212861808494489218047014344230916373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947307188431934100537788063956411680999639131192510845526345084040260308122073652788920212861808494489218047014344230916373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947307188431934100537788063956411680999639131192510845526345084040260308122073652788920212861808494489218047014344230916373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P04AtanDown ^ 2)) * q11EdgeS000G007082P04AtanH1)) = q11EdgeS000G007082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P04AtanDown ^ 2) 0 5 q11EdgeS000G007082P04AtanH1 q11EdgeS000G007082P04AtanH0 q11EdgeS000G007082P04AtanH1_exact hBridge33
theorem q11EdgeS000G007082P04AtanP0_exact : (q11EdgeS000G007082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G007082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_67a32acb83ed30a3 : q11EdgeS000G007082P04AtanP1 = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P04AtanP1_exact : (q11EdgeS000G007082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G007082P04AtanP1 = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67a32acb83ed30a3
  have hBridge2 : q11EdgeS000G007082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P04AtanDown = N3.frac (8744477111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8744477111 : Int) * (8744477111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76465879944802906321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P04AtanDown ^ 2) = (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) := pow_two q11EdgeS000G007082P04AtanDown
  have hBridge10 : (q11EdgeS000G007082P04AtanDown ^ 2) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (76465879944802906321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76465879944802906321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P04AtanP0 * (q11EdgeS000G007082P04AtanDown ^ 2)) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76465879944802906321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (76465879944802906321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P04AtanP0 * (q11EdgeS000G007082P04AtanDown ^ 2)) = q11EdgeS000G007082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P04AtanDown ^ 2) 0 q11EdgeS000G007082P04AtanP0 q11EdgeS000G007082P04AtanP1 q11EdgeS000G007082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7bb053783e2a4140 : q11EdgeS000G007082P04AtanP2 = N3.frac (5847030795733011319832374110608301755041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P04AtanP2_exact : (q11EdgeS000G007082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G007082P04AtanP2 = N3.frac (5847030795733011319832374110608301755041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7bb053783e2a4140
  have hBridge2 : q11EdgeS000G007082P04AtanP1 = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67a32acb83ed30a3
  have hBridge3 : q11EdgeS000G007082P04AtanDown = N3.frac (8744477111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8744477111 : Int) * (8744477111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76465879944802906321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P04AtanDown ^ 2) = (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) := pow_two q11EdgeS000G007082P04AtanDown
  have hBridge10 : (q11EdgeS000G007082P04AtanDown ^ 2) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76465879944802906321 : Int) * (76465879944802906321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5847030795733011319832374110608301755041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P04AtanP1 * (q11EdgeS000G007082P04AtanDown ^ 2)) = N3.frac (5847030795733011319832374110608301755041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5847030795733011319832374110608301755041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5847030795733011319832374110608301755041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P04AtanP1 * (q11EdgeS000G007082P04AtanDown ^ 2)) = q11EdgeS000G007082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P04AtanDown ^ 2) 1 q11EdgeS000G007082P04AtanP1 q11EdgeS000G007082P04AtanP2 q11EdgeS000G007082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9dc85a4eeef9480e : q11EdgeS000G007082P04AtanP3 = N3.frac (447098354860085849044870999563326144644533761431901812514161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P04AtanP3_exact : (q11EdgeS000G007082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G007082P04AtanP3 = N3.frac (447098354860085849044870999563326144644533761431901812514161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9dc85a4eeef9480e
  have hBridge2 : q11EdgeS000G007082P04AtanP2 = N3.frac (5847030795733011319832374110608301755041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7bb053783e2a4140
  have hBridge3 : q11EdgeS000G007082P04AtanDown = N3.frac (8744477111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8744477111 : Int) * (8744477111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76465879944802906321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P04AtanDown ^ 2) = (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) := pow_two q11EdgeS000G007082P04AtanDown
  have hBridge10 : (q11EdgeS000G007082P04AtanDown ^ 2) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5847030795733011319832374110608301755041 : Int) * (76465879944802906321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (447098354860085849044870999563326144644533761431901812514161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P04AtanP2 * (q11EdgeS000G007082P04AtanDown ^ 2)) = N3.frac (447098354860085849044870999563326144644533761431901812514161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (447098354860085849044870999563326144644533761431901812514161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (447098354860085849044870999563326144644533761431901812514161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P04AtanP2 * (q11EdgeS000G007082P04AtanDown ^ 2)) = q11EdgeS000G007082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P04AtanDown ^ 2) 2 q11EdgeS000G007082P04AtanP2 q11EdgeS000G007082P04AtanP3 q11EdgeS000G007082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1d421f4d9e85bbd3 : q11EdgeS000G007082P04AtanP4 = N3.frac (34187769126250211545824276920377352139884279958826197982455411802205960768911681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P04AtanP4_exact : (q11EdgeS000G007082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G007082P04AtanP4 = N3.frac (34187769126250211545824276920377352139884279958826197982455411802205960768911681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d421f4d9e85bbd3
  have hBridge2 : q11EdgeS000G007082P04AtanP3 = N3.frac (447098354860085849044870999563326144644533761431901812514161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9dc85a4eeef9480e
  have hBridge3 : q11EdgeS000G007082P04AtanDown = N3.frac (8744477111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8744477111 : Int) * (8744477111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76465879944802906321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P04AtanDown ^ 2) = (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) := pow_two q11EdgeS000G007082P04AtanDown
  have hBridge10 : (q11EdgeS000G007082P04AtanDown ^ 2) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (447098354860085849044870999563326144644533761431901812514161 : Int) * (76465879944802906321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (34187769126250211545824276920377352139884279958826197982455411802205960768911681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P04AtanP3 * (q11EdgeS000G007082P04AtanDown ^ 2)) = N3.frac (34187769126250211545824276920377352139884279958826197982455411802205960768911681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34187769126250211545824276920377352139884279958826197982455411802205960768911681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (34187769126250211545824276920377352139884279958826197982455411802205960768911681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P04AtanP3 * (q11EdgeS000G007082P04AtanDown ^ 2)) = q11EdgeS000G007082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P04AtanDown ^ 2) 3 q11EdgeS000G007082P04AtanP3 q11EdgeS000G007082P04AtanP4 q11EdgeS000G007082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_74d274ae4ace9cf8 : q11EdgeS000G007082P04AtanP5 = N3.frac (2614197849588488030899956755391914148999628235122845282675885711301072567753423694530463072965635601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P04AtanP5_exact : (q11EdgeS000G007082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G007082P04AtanP5 = N3.frac (2614197849588488030899956755391914148999628235122845282675885711301072567753423694530463072965635601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_74d274ae4ace9cf8
  have hBridge2 : q11EdgeS000G007082P04AtanP4 = N3.frac (34187769126250211545824276920377352139884279958826197982455411802205960768911681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d421f4d9e85bbd3
  have hBridge3 : q11EdgeS000G007082P04AtanDown = N3.frac (8744477111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8744477111 : Int) * (8744477111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76465879944802906321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P04AtanDown ^ 2) = (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) := pow_two q11EdgeS000G007082P04AtanDown
  have hBridge10 : (q11EdgeS000G007082P04AtanDown ^ 2) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34187769126250211545824276920377352139884279958826197982455411802205960768911681 : Int) * (76465879944802906321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2614197849588488030899956755391914148999628235122845282675885711301072567753423694530463072965635601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P04AtanP4 * (q11EdgeS000G007082P04AtanDown ^ 2)) = N3.frac (2614197849588488030899956755391914148999628235122845282675885711301072567753423694530463072965635601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2614197849588488030899956755391914148999628235122845282675885711301072567753423694530463072965635601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2614197849588488030899956755391914148999628235122845282675885711301072567753423694530463072965635601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P04AtanP4 * (q11EdgeS000G007082P04AtanDown ^ 2)) = q11EdgeS000G007082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P04AtanDown ^ 2) 4 q11EdgeS000G007082P04AtanP4 q11EdgeS000G007082P04AtanP5 q11EdgeS000G007082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7efc2395e9002788 : q11EdgeS000G007082P04AtanP6 = N3.frac (199896938918595251553056259821432300583291319030057228813411226553178359436142314319660243441845285832059479383825533921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G007082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P04AtanP6_exact : (q11EdgeS000G007082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G007082P04AtanP6 = N3.frac (199896938918595251553056259821432300583291319030057228813411226553178359436142314319660243441845285832059479383825533921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7efc2395e9002788
  have hBridge2 : q11EdgeS000G007082P04AtanP5 = N3.frac (2614197849588488030899956755391914148999628235122845282675885711301072567753423694530463072965635601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_74d274ae4ace9cf8
  have hBridge3 : q11EdgeS000G007082P04AtanDown = N3.frac (8744477111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8744477111 : Int) * (8744477111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76465879944802906321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P04AtanDown ^ 2) = (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanDown) := pow_two q11EdgeS000G007082P04AtanDown
  have hBridge10 : (q11EdgeS000G007082P04AtanDown ^ 2) = N3.frac (76465879944802906321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2614197849588488030899956755391914148999628235122845282675885711301072567753423694530463072965635601 : Int) * (76465879944802906321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (199896938918595251553056259821432300583291319030057228813411226553178359436142314319660243441845285832059479383825533921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P04AtanP5 * (q11EdgeS000G007082P04AtanDown ^ 2)) = N3.frac (199896938918595251553056259821432300583291319030057228813411226553178359436142314319660243441845285832059479383825533921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199896938918595251553056259821432300583291319030057228813411226553178359436142314319660243441845285832059479383825533921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (199896938918595251553056259821432300583291319030057228813411226553178359436142314319660243441845285832059479383825533921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P04AtanP5 * (q11EdgeS000G007082P04AtanDown ^ 2)) = q11EdgeS000G007082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P04AtanDown ^ 2) 5 q11EdgeS000G007082P04AtanP5 q11EdgeS000G007082P04AtanP6 q11EdgeS000G007082P04AtanP5_exact hBridge19
def q11EdgeS000G007082P04AtanSeries : QI := ⟨((1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649 : Rat) / (45045 * 2 ^ 520)), ((1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G007082P04AtanShifted : QI := ⟨((1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649 : Rat) / (45045 * 2 ^ 520)), ((1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G007082P04AtanPositive : QI := ⟨((4608821548285108726094814530278884865090673099502576726601861368565336069708448070644654524918246173210419116702686136404931226409762325237249102129308705041763104094134280557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4608821548287790823801076087069763965657298654111272396216945424409765324652369438363139211881172724993484849009419451876139779644195628591605478435131884408639582151250468499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G007082P04AtanValue : QI := ⟨((1718364533425 : Rat) / 1099511627776), ((1718364533427 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0ec31f441b15316d : q11EdgeS000G007082P04AtanSeries.lo = N3.frac (1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe30e671a8b3a0f1 : q11EdgeS000G007082P04AtanSeries.hi = N3.frac (1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P04AtanSeries_exact : atser q11EdgeS000G007082P04AtanRatio = q11EdgeS000G007082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G007082P04AtanRatio q11EdgeS000G007082P04AtanDown q11EdgeS000G007082P04AtanUp q11EdgeS000G007082P04AtanH0 q11EdgeS000G007082P04AtanP6 q11EdgeS000G007082P04AtanSeries
    q11EdgeS000G007082P04AtanDown_exact q11EdgeS000G007082P04AtanUp_exact q11EdgeS000G007082P04AtanH0_exact q11EdgeS000G007082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P04AtanDown = N3.frac (8744477111) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G007082P04AtanUp = N3.frac (1093059639) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G007082P04AtanH0 = N3.frac (8947307188431934100537788063956411680999639131192510845526345084040260308122073652788920212861808494489218047014344230916373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_494eaf9dbe5a9bad
  have hBridge7 : q11EdgeS000G007082P04AtanP6 = N3.frac (199896938918595251553056259821432300583291319030057228813411226553178359436142314319660243441845285832059479383825533921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7efc2395e9002788
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (8744477111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8744477111 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G007082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8744477111 : Int) * (8947307188431934100537788063956411680999639131192510845526345084040260308122073652788920212861808494489218047014344230916373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (78239522914328811723613060515835846046194377981972837223324381334877427666855280450668874115775332186126336848405055015923122253638403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanH0) = N3.frac (78239522914328811723613060515835846046194377981972837223324381334877427666855280450668874115775332186126336848405055015923122253638403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8744477111 : Int) * (199896938918595251553056259821432300583291319030057228813411226553178359436142314319660243441845285832059479383825533921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1747994206932621269478987666103783699686662888303334158378964160424703588389877333706836536073903961561696707462438764989538582231 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanP6) = N3.frac (1747994206932621269478987666103783699686662888303334158378964160424703588389877333706836536073903961561696707462438764989538582231) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1747994206932621269478987666103783699686662888303334158378964160424703588389877333706836536073903961561696707462438764989538582231 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1747994206932621269478987666103783699686662888303334158378964160424703588389877333706836536073903961561696707462438764989538582231 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanP6) / (13 : Rat)) = N3.frac (1747994206932621269478987666103783699686662888303334158378964160424703588389877333706836536073903961561696707462438764989538582231) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((78239522914328811723613060515835846046194377981972837223324381334877427666855280450668874115775332186126336848405055015923122253638403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1747994206932621269478987666103783699686662888303334158378964160424703588389877333706836536073903961561696707462438764989538582231 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanH0) - ((q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanP6) / (13 : Rat))) = N3.frac (1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((78239522914328811723613060515835846046194377981972837223324381334877427666855280450668874115775332186126336848405055015923122253638403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1747994206932621269478987666103783699686662888303334158378964160424703588389877333706836536073903961561696707462438764989538582231 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1229615131751012746304559604177697661650454447571697936637379464001919593887170124667616403761506640298019613352562750783783053778567965272833181533759360830479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanH0) + ((q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanP6) / (13 : Rat))) = N3.frac (1229615131751012746304559604177697661650454447571697936637379464001919593887170124667616403761506640298019613352562750783783053778567965272833181533759360830479) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1093059639 : Int) * 1099511627776 - (8744477111 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G007082P04AtanUp - q11EdgeS000G007082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1229615131751012746304559604177697661650454447571697936637379464001919593887170124667616403761506640298019613352562750783783053778567965272833181533759360830479 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanH0) + ((q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P04AtanUp - q11EdgeS000G007082P04AtanDown)) = N3.frac (1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G007082P04AtanSeries.lo = N3.frac (1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ec31f441b15316d
  have hBridge52 : q11EdgeS000G007082P04AtanSeries.hi = N3.frac (1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe30e671a8b3a0f1
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanH0) - ((q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanP6) / (13 : Rat))) = q11EdgeS000G007082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanH0) + ((q11EdgeS000G007082P04AtanDown * q11EdgeS000G007082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P04AtanUp - q11EdgeS000G007082P04AtanDown)) = q11EdgeS000G007082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4d256ad78a02dea8 : q11EdgeS000G007082P04AtanShifted.lo = N3.frac (1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2398e14f280fac1a : q11EdgeS000G007082P04AtanShifted.hi = N3.frac (1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P04AtanShifted_exact : atanS q11EdgeS000G007082P04AtanReduced = q11EdgeS000G007082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G007082P04AtanReduced q11EdgeS000G007082P04AtanRatio q11EdgeS000G007082P04AtanIndex q11EdgeS000G007082P04AtanSeries q11EdgeS000G007082P04AtanShifted
    q11EdgeS000G007082P04AtanIndex_exact q11EdgeS000G007082P04AtanRatio_exact q11EdgeS000G007082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P04AtanSeries.lo = N3.frac (1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ec31f441b15316d
  have hBridge5 : q11EdgeS000G007082P04AtanSeries.hi = N3.frac (1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe30e671a8b3a0f1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G007082P04AtanSeries.lo) = N3.frac (1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G007082P04AtanSeries.hi) = N3.frac (1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G007082P04AtanShifted.lo = N3.frac (1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d256ad78a02dea8
  have hBridge17 : q11EdgeS000G007082P04AtanShifted.hi = N3.frac (1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2398e14f280fac1a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G007082P04AtanSeries.lo) = q11EdgeS000G007082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G007082P04AtanSeries.hi) = q11EdgeS000G007082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G007082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_69672522301f4ce5 : q11EdgeS000G007082P04AtanPositive.lo = N3.frac (4608821548285108726094814530278884865090673099502576726601861368565336069708448070644654524918246173210419116702686136404931226409762325237249102129308705041763104094134280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_23e682eeda47feee : q11EdgeS000G007082P04AtanPositive.hi = N3.frac (4608821548287790823801076087069763965657298654111272396216945424409765324652369438363139211881172724993484849009419451876139779644195628591605478435131884408639582151250468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P04AtanPositive_exact : atanP q11EdgeS000G007082P04AtanMagnitude = q11EdgeS000G007082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G007082P04AtanMagnitude q11EdgeS000G007082P04AtanReduced q11EdgeS000G007082P04AtanShifted q11EdgeS000G007082P04AtanPositive
    q11EdgeS000G007082P04AtanReduced_exact q11EdgeS000G007082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P04AtanMagnitude = N3.frac (8281851056721674430419) (65866021950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt7 : (1 : Int) * 65866021950000000000 < (8281851056721674430419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8215985034771674430418 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G007082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G007082P04AtanShifted.lo = N3.frac (1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d256ad78a02dea8
  have hBridge24 : q11EdgeS000G007082P04AtanShifted.hi = N3.frac (1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2398e14f280fac1a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1229615131891631909753543474240281708866487623814143539973723089492370319133494994642752746119825828710514609193457154896146815106893419337306722345381201808399 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4608821548285108726094814530278884865090673099502576726601861368565336069708448070644654524918246173210419116702686136404931226409762325237249102129308705041763104094134280557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P04AtanShifted.hi) = N3.frac (4608821548285108726094814530278884865090673099502576726601861368565336069708448070644654524918246173210419116702686136404931226409762325237249102129308705041763104094134280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1229615131751012746304559592064097807607389050082313410538158425173345777945064407101394772018310772756169690764185555791628600156009782558132540156256985969649 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4608821548287790823801076087069763965657298654111272396216945424409765324652369438363139211881172724993484849009419451876139779644195628591605478435131884408639582151250468499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P04AtanShifted.lo) = N3.frac (4608821548287790823801076087069763965657298654111272396216945424409765324652369438363139211881172724993484849009419451876139779644195628591605478435131884408639582151250468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G007082P04AtanPositive.lo = N3.frac (4608821548285108726094814530278884865090673099502576726601861368565336069708448070644654524918246173210419116702686136404931226409762325237249102129308705041763104094134280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69672522301f4ce5
  have hBridge46 : q11EdgeS000G007082P04AtanPositive.hi = N3.frac (4608821548287790823801076087069763965657298654111272396216945424409765324652369438363139211881172724993484849009419451876139779644195628591605478435131884408639582151250468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23e682eeda47feee
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4608821548285108726094814530278884865090673099502576726601861368565336069708448070644654524918246173210419116702686136404931226409762325237249102129308705041763104094134280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4608821548285108726094814530278884865090673099502576726601861368565336069708448070644654524918246173210419116702686136404931226409762325237249102129308705041763104094134280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P04AtanShifted.hi) = q11EdgeS000G007082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4608821548287790823801076087069763965657298654111272396216945424409765324652369438363139211881172724993484849009419451876139779644195628591605478435131884408639582151250468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4608821548287790823801076087069763965657298654111272396216945424409765324652369438363139211881172724993484849009419451876139779644195628591605478435131884408639582151250468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P04AtanShifted.lo) = q11EdgeS000G007082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G007082P04AtanValue_exact : atanI q11EdgeS000G007082P04AtanArgument = q11EdgeS000G007082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G007082P04AtanArgument q11EdgeS000G007082P04AtanMagnitude q11EdgeS000G007082P04AtanPositive q11EdgeS000G007082P04AtanValue
    q11EdgeS000G007082P04AtanMagnitude_exact q11EdgeS000G007082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P04AtanArgument = N3.frac (8281851056721674430419) (65866021950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt7 : (0 : Int) * 65866021950000000000 ≤ (8281851056721674430419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281851056721674430419 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G007082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P04AtanPositive.lo = N3.frac (4608821548285108726094814530278884865090673099502576726601861368565336069708448070644654524918246173210419116702686136404931226409762325237249102129308705041763104094134280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69672522301f4ce5
  have hBridge10 : q11EdgeS000G007082P04AtanPositive.hi = N3.frac (4608821548287790823801076087069763965657298654111272396216945424409765324652369438363139211881172724993484849009419451876139779644195628591605478435131884408639582151250468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23e682eeda47feee
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1718364533425 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4608821548285108726094814530278884865090673099502576726601861368565336069708448070644654524918246173210419116702686136404931226409762325237249102129308705041763104094134280557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2166918128321171572309722224552531799875672023600926071390487775413900020814903611167657117165153755782130423999101364166746122557590311357460416667885123520112748749737951232 rfl
  have hInt13 : (4608821548285108726094814530278884865090673099502576726601861368565336069708448070644654524918246173210419116702686136404931226409762325237249102129308705041763104094134280557 : Int) * 1099511627776 < ((1718364533425 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 782079470332462638385160373319452276356300795679270997455009418103906916366067695326680909011253299395103389731417503805457703864597839244283253837383714879887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G007082P04AtanPositive.lo) = N3.frac (1718364533425) 1099511627776 := root129_rdn_cert (1718364533425 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1718364533427 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4608821548287790823801076087069763965657298654111272396216945424409765324652369438363139211881172724993484849009419451876139779644195628591605478435131884408639582151250468499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2166918144533457576366186320709815210929453627004102607117486906961971700333289791410497806718105260786715629146423324960253400188582413576158279468589770425878453218101428223 rfl
  have hInt17 : (4608821548287790823801076087069763965657298654111272396216945424409765324652369438363139211881172724993484849009419451876139779644195628591605478435131884408639582151250468499 : Int) * 1099511627776 ≤ (1718364533427 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 782079454120176634328696277162168865302519192276094461728010286555835236847681515083840219458301794390518184584095543011950426233605737025585391036679067974121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G007082P04AtanPositive.hi) = N3.frac (1718364533427) 1099511627776 := root129_rup_cert (1718364533427 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G007082P04AtanValue.lo = N3.frac (1718364533425) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G007082P04AtanValue.hi = N3.frac (1718364533427) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718364533425 : Int) * 1099511627776 = (1718364533425 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G007082P04AtanPositive.lo) = q11EdgeS000G007082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718364533427 : Int) * 1099511627776 = (1718364533427 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G007082P04AtanPositive.hi) = q11EdgeS000G007082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G007082P04 : EV := ⟨⟨((-879506775445 : Rat) / 1099511627776), ((-219876693553 : Rat) / 274877906944)⟩, ⟨((1109686777059 : Rat) / 2199023255552), ((1109686778547 : Rat) / 2199023255552)⟩, ⟨((1718364533425 : Rat) / 1099511627776), ((1718364533427 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G007082P04AtU_exact : edge q11EdgeS000G007082P04U q11EdgeS000G007082Y = q11EdgeS000G007082P04 := by
  refine q11Edge082_exact q11EdgeS000G007082P04U q11EdgeS000G007082Y q11EdgeS000G007082P04LogArgument q11EdgeS000G007082P04AtanArgument q11EdgeS000G007082P04LogValue q11EdgeS000G007082P04AtanValue q11EdgeS000G007082P04
    q11EdgeS000G007082P04LogArgument_exact q11EdgeS000G007082P04AtanArgument_exact q11EdgeS000G007082P04LogValue_exact q11EdgeS000G007082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P04U = N3.frac (8281851056721674430419) (5000165455763525405000) := rfl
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
  have hInt18 : (0 : Int) * 5000165455763525405000 ≤ (8281851056721674430419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281851056721674430419 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G007082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000033091152705081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000033091152705080 rfl
  have hInt22 : (0 : Int) * 1000033091152705081 ≤ (13173204390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13173204390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G007082P04LogValue.lo = N3.frac (1109686777059) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G007082P04LogValue.hi = N3.frac (1109686778547) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1109686777059 : Int) * (2199023255552 : Int) = (1109686777059 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P04LogValue.lo) = N3.frac (1109686777059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1109686778547 : Int) * (2199023255552 : Int) = (1109686778547 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P04LogValue.hi) = N3.frac (1109686778547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G007082P04AtanValue.lo = N3.frac (1718364533425) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G007082P04AtanValue.hi = N3.frac (1718364533427) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1109686777059 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089336478493 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1089336478493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8281851056721674430419 : Int) * (-1089336478493 : Int) * (10995480118831757477959759298560000 : Int) = (-9021722465532719621259075018478567 : Int) * 5000165455763525405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9021722465532719621259075018478567) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13173204390000000 : Int) * (1718364533425 : Int) * (8590218842837310529656061952 : Int) = (176846618869800872935546875 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G007082Y * q11EdgeS000G007082P04AtanValue.lo) = N3.frac (176846618869800872935546875) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9021722465532719621259075018478567 : Int) * 8590218842837310529656061952 + (176846618869800872935546875 : Int) * 10995480118831757477959759298560000) * (10995480118831757477959759298560000 : Int) = (-8795358793379374503901575018478567 : Int) * 10995480118831757477959759298560000 * 8590218842837310529656061952 := rfl
  have hBridge57 : ((q11EdgeS000G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P04AtanValue.lo)) = N3.frac (-8795358793379374503901575018478567) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1109686778547 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089336477005 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1089336477005) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2199096023766351495591951859712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8281851056721674430419 : Int) * (-1089336477005 : Int) * (2199096023766351495591951859712000 : Int) = (-1804344490641865049771444693203019 : Int) * 5000165455763525405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P04LogValue.hi) - (1 : Rat))) = N3.frac (-1804344490641865049771444693203019) (2199096023766351495591951859712000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5299333030744793664192512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13173204390000000 : Int) * (1718364533427 : Int) * (5299333030744793664192512 : Int) = (109097235576808577578125 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G007082Y * q11EdgeS000G007082P04AtanValue.hi) = N3.frac (109097235576808577578125) (5299333030744793664192512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2199096023766351495591951859712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5299333030744793664192512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2199096023766351495591951859712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1804344490641865049771444693203019 : Int) * 5299333030744793664192512 + (109097235576808577578125 : Int) * 2199096023766351495591951859712000) * (2199096023766351495591951859712000 : Int) = (-1759071756211143333482384693203019 : Int) * 2199096023766351495591951859712000 * 5299333030744793664192512 := rfl
  have hBridge77 : ((q11EdgeS000G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P04AtanValue.hi)) = N3.frac (-1759071756211143333482384693203019) (2199096023766351495591951859712000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995480118831757477959759298560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-879506775445 : Int) * 10995480118831757477959759298560000 ≤ (-8795358793379374503901575018478567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 813127213120346687314150721323008 rfl
  have hInt80 : (-8795358793379374503901575018478567 : Int) * 1099511627776 < ((-879506775445 : Int)+1) * 10995480118831757477959759298560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10182352905711410790645608577236991 rfl
  have hBridge81 : (rdn ((q11EdgeS000G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P04AtanValue.lo))) = N3.frac (-879506775445) 1099511627776 := root129_rdn_cert (-879506775445 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2199096023766351495591951859712000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-879506774212 : Int)-1) * 2199096023766351495591951859712000 < (-1759071756211143333482384693203019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 877341753118072413809651279200255 rfl
  have hInt84 : (-1759071756211143333482384693203019 : Int) * 1099511627776 ≤ (-879506774212 : Int) * 2199096023766351495591951859712000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1321754270648279081782300580511744 rfl
  have hBridge85 : (rup ((q11EdgeS000G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P04AtanValue.hi))) = N3.frac (-879506774212) 1099511627776 := root129_rup_cert (-879506774212 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G007082P04.g.lo = N3.frac (-879506775445) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-879506775445 : Int) * 1099511627776 = (-879506775445 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P04AtanValue.lo))) = q11EdgeS000G007082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G007082P04.g.hi = N3.frac (-219876693553) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-879506774212 : Int) * 274877906944 = (-219876693553 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P04AtanValue.hi))) = q11EdgeS000G007082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G007082P04.l.lo = N3.frac (1109686777059) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109686777059 : Int) * 2199023255552 = (1109686777059 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P04LogValue.lo) = q11EdgeS000G007082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G007082P04.l.hi = N3.frac (1109686778547) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1109686778547 : Int) * 2199023255552 = (1109686778547 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P04LogValue.hi) = q11EdgeS000G007082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G007082P04.a.lo = N3.frac (1718364533425) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1718364533425 : Int) * 1099511627776 = (1718364533425 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G007082P04AtanValue.lo = q11EdgeS000G007082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G007082P04.a.hi = N3.frac (1718364533427) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1718364533427 : Int) * 1099511627776 = (1718364533427 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G007082P04AtanValue.hi = q11EdgeS000G007082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G007082P04_exact : edge (q11EdgeS000G007082X - pinnedEdge 4) q11EdgeS000G007082Y = q11EdgeS000G007082P04 := by
  rw [q11EdgeS000G007082P04U_exact]
  exact q11EdgeS000G007082P04AtU_exact

end Li2Lean.P0.Q11Data
end
