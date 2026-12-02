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
def q11EdgeS000G007082P08U : Rat := ((5781768328839911727919 : Rat) / 5000165455763525405000)
def q11EdgeS000G007082P08LogArgument : Rat := ((33433183341223783520103606809559880284070561 : Rat) / 25001654585010863733774739594080414025000000)
def q11EdgeS000G007082P08AtanArgument : Rat := ((5781768328839911727919 : Rat) / 65866021950000000000)
theorem q11EdgeS000G007082P08U_exact : q11EdgeS000G007082X - pinnedEdge 8 = q11EdgeS000G007082P08U := by
  have hBridge1 : q11EdgeS000G007082X = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031975148544318484169 : Int) * 32 - (40 : Int) * 5000165455763525405000) * (5000165455763525405000 : Int) = (5781768328839911727919 : Int) * 5000165455763525405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G007082X - pinnedEdge 8) = N3.frac (5781768328839911727919) (5000165455763525405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G007082P08U = N3.frac (5781768328839911727919) (5000165455763525405000) := rfl
  have hInt9 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5781768328839911727919 : Int) * 5000165455763525405000 = (5781768328839911727919 : Int) * 5000165455763525405000 := rfl
  have hBridge12 : (q11EdgeS000G007082X - pinnedEdge 8) = q11EdgeS000G007082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G007082P08LogArgument_exact : q11EdgeS000G007082P08U ^ 2 + q11EdgeS000G007082Y ^ 2 = q11EdgeS000G007082P08LogArgument := by
  have hBridge1 : q11EdgeS000G007082P08U = N3.frac (5781768328839911727919) (5000165455763525405000) := rfl
  have hInt2 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5781768328839911727919 : Int) * (5781768328839911727919 : Int) * (25001654585010863733774739594080414025000000 : Int) = (33428845008376265638301106809559880284070561 : Int) * 5000165455763525405000 * 5000165455763525405000 := rfl
  have hBridge6 : (q11EdgeS000G007082P08U * q11EdgeS000G007082P08U) = N3.frac (33428845008376265638301106809559880284070561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P08U ^ 2) = (q11EdgeS000G007082P08U * q11EdgeS000G007082P08U) := pow_two q11EdgeS000G007082P08U
  have hBridge8 : (q11EdgeS000G007082P08U ^ 2) = N3.frac (33428845008376265638301106809559880284070561) (25001654585010863733774739594080414025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33428845008376265638301106809559880284070561 : Int) * 1000066183400434549350989583763216561 + (173533313900715272100000000000000 : Int) * 25001654585010863733774739594080414025000000) * (25001654585010863733774739594080414025000000 : Int) = (33433183341223783520103606809559880284070561 : Int) * 25001654585010863733774739594080414025000000 * 1000066183400434549350989583763216561 := rfl
  have hBridge21 : ((q11EdgeS000G007082P08U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = N3.frac (33433183341223783520103606809559880284070561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G007082P08LogArgument = N3.frac (33433183341223783520103606809559880284070561) (25001654585010863733774739594080414025000000) := rfl
  have hInt23 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33433183341223783520103606809559880284070561 : Int) * 25001654585010863733774739594080414025000000 = (33433183341223783520103606809559880284070561 : Int) * 25001654585010863733774739594080414025000000 := rfl
  have hBridge26 : ((q11EdgeS000G007082P08U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = q11EdgeS000G007082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G007082P08AtanArgument_exact : q11EdgeS000G007082P08U / q11EdgeS000G007082Y = q11EdgeS000G007082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G007082P08U = N3.frac (5781768328839911727919) (5000165455763525405000) := rfl
  have hBridge2 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13173204390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5781768328839911727919 : Int) * 1000033091152705081 * (65866021950000000000 : Int) = (5781768328839911727919 : Int) * 5000165455763525405000 * (13173204390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G007082P08U / q11EdgeS000G007082Y) = N3.frac (5781768328839911727919) (65866021950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G007082P08AtanArgument = N3.frac (5781768328839911727919) (65866021950000000000) := rfl
  have hInt10 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5781768328839911727919 : Int) * 65866021950000000000 = (5781768328839911727919 : Int) * 65866021950000000000 := rfl
  have hBridge13 : (q11EdgeS000G007082P08U / q11EdgeS000G007082Y) = q11EdgeS000G007082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G007082P08LogK : Int := 1
def q11EdgeS000G007082P08LogDown : Rat := ((367577410849 : Rat) / 549755813888)
def q11EdgeS000G007082P08LogUp : Rat := ((735154821699 : Rat) / 1099511627776)
def q11EdgeS000G007082P08LogY : Rat := ((-182178403039 : Rat) / 917333224737)
theorem q11EdgeS000G007082P08LogK_exact : logRed q11EdgeS000G007082P08LogArgument = q11EdgeS000G007082P08LogK := by
  have hBridge1 : q11EdgeS000G007082P08LogArgument = N3.frac (33433183341223783520103606809559880284070561) (25001654585010863733774739594080414025000000) := rfl
  have hInt2 : (25001654585010863733774739594080414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9233009547680977089741749218506037538612959 : Int) * 33433183341223783520103606809559880284070561 + (12346738890791441278236945519468233212467377 : Int) * 25001654585010863733774739594080414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G007082P08LogArgument.num = (33433183341223783520103606809559880284070561 : Int) ∧ q11EdgeS000G007082P08LogArgument.den = (25001654585010863733774739594080414025000000 : Nat) := N3.canonical hInt2 (-9233009547680977089741749218506037538612959) (12346738890791441278236945519468233212467377) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33433183341223783520103606809559880284070561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33433183341223783520103606809559880284070561 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33433183341223783520103606809559880284070561 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001654585010863733774739594080414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001654585010863733774739594080414025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001654585010863733774739594080414025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33433183341223783520103606809559880284070561 : Int) * 1 * (25001654585010863733774739594080414025000000 : Int) = (33433183341223783520103606809559880284070561 : Int) * 25001654585010863733774739594080414025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G007082P08LogArgument / pow2z (0 : Int)) = N3.frac (33433183341223783520103606809559880284070561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25001654585010863733774739594080414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001654585010863733774739594080414024999999 rfl
  have hInt41 : (4 : Int) * 25001654585010863733774739594080414025000000 < (33433183341223783520103606809559880284070561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292931683627895625211862052357984752211682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G007082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G007082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G007082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33433183341223783520103606809559880284070561 : Int) - (Nat.log2 25001654585010863733774739594080414025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G007082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G007082P08LogDown_exact : rdn (q11EdgeS000G007082P08LogArgument / pow2z q11EdgeS000G007082P08LogK) = q11EdgeS000G007082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G007082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P08LogArgument = N3.frac (33433183341223783520103606809559880284070561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50003309170021727467549479188160828050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33433183341223783520103606809559880284070561 : Int) * 1 * (50003309170021727467549479188160828050000000 : Int) = (33433183341223783520103606809559880284070561 : Int) * 25001654585010863733774739594080414025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P08LogArgument / pow2z q11EdgeS000G007082P08LogK) = N3.frac (33433183341223783520103606809559880284070561) (50003309170021727467549479188160828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50003309170021727467549479188160828050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735154821698 : Int) * 50003309170021727467549479188160828050000000 ≤ (33433183341223783520103606809559880284070561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45117238882273489782726671636324779451502336 rfl
  have hInt18 : (33433183341223783520103606809559880284070561 : Int) * 1099511627776 < ((735154821698 : Int)+1) * 50003309170021727467549479188160828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4886070287748237684822807551836048598497663 rfl
  have hBridge19 : (rdn (q11EdgeS000G007082P08LogArgument / pow2z q11EdgeS000G007082P08LogK)) = N3.frac (735154821698) 1099511627776 := root129_rdn_cert (735154821698 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P08LogDown = N3.frac (367577410849) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735154821698 : Int) * 549755813888 = (367577410849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G007082P08LogArgument / pow2z q11EdgeS000G007082P08LogK)) = q11EdgeS000G007082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P08LogUp_exact : rup (q11EdgeS000G007082P08LogArgument / pow2z q11EdgeS000G007082P08LogK) = q11EdgeS000G007082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G007082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P08LogArgument = N3.frac (33433183341223783520103606809559880284070561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50003309170021727467549479188160828050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33433183341223783520103606809559880284070561 : Int) * 1 * (50003309170021727467549479188160828050000000 : Int) = (33433183341223783520103606809559880284070561 : Int) * 25001654585010863733774739594080414025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P08LogArgument / pow2z q11EdgeS000G007082P08LogK) = N3.frac (33433183341223783520103606809559880284070561) (50003309170021727467549479188160828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50003309170021727467549479188160828050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735154821699 : Int)-1) * 50003309170021727467549479188160828050000000 < (33433183341223783520103606809559880284070561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45117238882273489782726671636324779451502335 rfl
  have hInt18 : (33433183341223783520103606809559880284070561 : Int) * 1099511627776 ≤ (735154821699 : Int) * 50003309170021727467549479188160828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886070287748237684822807551836048598497664 rfl
  have hBridge19 : (rup (q11EdgeS000G007082P08LogArgument / pow2z q11EdgeS000G007082P08LogK)) = N3.frac (735154821699) 1099511627776 := root129_rup_cert (735154821699 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P08LogUp = N3.frac (735154821699) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735154821699 : Int) * 1099511627776 = (735154821699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G007082P08LogArgument / pow2z q11EdgeS000G007082P08LogK)) = q11EdgeS000G007082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P08LogY_exact : logCoordinate q11EdgeS000G007082P08LogDown = q11EdgeS000G007082P08LogY := by
  have hBridge1 : q11EdgeS000G007082P08LogDown = N3.frac (367577410849) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367577410849 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182178403039 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G007082P08LogDown - (1 : Rat)) = N3.frac (-182178403039) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367577410849 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917333224737 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G007082P08LogDown + (1 : Rat)) = N3.frac (917333224737) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182178403039 : Int) * 549755813888 * (917333224737 : Int) = (-182178403039 : Int) * 549755813888 * (917333224737 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G007082P08LogDown - (1 : Rat)) / (q11EdgeS000G007082P08LogDown + (1 : Rat))) = N3.frac (-182178403039) (917333224737) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G007082P08LogDown = ((q11EdgeS000G007082P08LogDown - (1 : Rat)) / (q11EdgeS000G007082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G007082P08LogDown = N3.frac (-182178403039) (917333224737) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G007082P08LogY = N3.frac (-182178403039) (917333224737) := rfl
  have hInt23 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182178403039 : Int) * 917333224737 = (-182178403039 : Int) * 917333224737 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G007082P08LogDown = q11EdgeS000G007082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G007082P08LogH0 : Rat := ((54880780089932850910938661313283610468366417613665967909219755385726107692818310954278458512258298771529825645610979981316 : Rat) / 54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955)
def q11EdgeS000G007082P08LogH1 : Rat := ((21972748717367247212744198453564571401131337968719266992181576948065928035885740076580817090126041 : Rat) / 64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195)
def q11EdgeS000G007082P08LogH2 : Rat := ((15738902948065223418853991365370510031099501418733618756375405069709517856 : Rat) / 76471958933041397662431891046562232693661664514620548897638333463644322155)
def q11EdgeS000G007082P08LogH3 : Rat := ((2678667968948955019537346040439089223961717543485 : Rat) / 18175148342181684752996440574547934990495919964399)
def q11EdgeS000G007082P08LogH4 : Rat := ((353896423410177027993724 : Rat) / 3085500899090072278636953)
def q11EdgeS000G007082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P08LogP1 : Rat := ((33188970533840324435521 : Rat) / 841500245206383348719169)
def q11EdgeS000G007082P08LogP2 : Rat := ((1101507765096121309947038800162319687286541441 : Rat) / 708122662682403302064796386021348116512828050561)
def q11EdgeS000G007082P08LogP3 : Rat := ((36557908758571479959352026935282688180430685027225366229588698925761 : Rat) / 595885394283439462304664086077108306703857126087952329072506494521903809)
def q11EdgeS000G007082P08LogP4 : Rat := ((1213319356567051963586509260496091492104660005161370856538123143750622203113403931410356481 : Rat) / 501437705404416730097101693383770973748967678664148558482430807554201426777852795594195572414721)
def q11EdgeS000G007082P08LogP5 : Rat := ((40268820373241989561566355708624309534110780290813984314619593320599662002535331478528474946345844384309708961601 : Rat) / 421959952053542895274229620674999341377859500249607533165928836318603275309543751429188092865194311863053600083830486849)
def q11EdgeS000G007082P08LogP6 : Rat := ((1336480692800037326986360488348786765232508464290172515944792997412621461916884380685772772091254048338871520716270781475730155389429121 : Rat) / 355079403120330107421463742730972288831456233078198478387469418730484987019368731594443854970668659104197497229297422778897189064054877848708481)
theorem q11EdgeS000G007082P08LogH6_exact : hsum (q11EdgeS000G007082P08LogY ^ 2) 6 0 = q11EdgeS000G007082P08LogH6 := by
  have hBridge1 : q11EdgeS000G007082P08LogY = N3.frac (-182178403039) (917333224737) := rfl
  have hInt2 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182178403039 : Int) * (-182178403039 : Int) * (841500245206383348719169 : Int) = (33188970533840324435521 : Int) * 917333224737 * 917333224737 := rfl
  have hBridge6 : (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) = N3.frac (33188970533840324435521) (841500245206383348719169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P08LogY ^ 2) = (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) := pow_two q11EdgeS000G007082P08LogY
  have hBridge8 : (q11EdgeS000G007082P08LogY ^ 2) = N3.frac (33188970533840324435521) (841500245206383348719169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G007082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G007082P08LogH5_exact : hsum (q11EdgeS000G007082P08LogY ^ 2) 5 1 = q11EdgeS000G007082P08LogH5 := by
  have hBridge1 : q11EdgeS000G007082P08LogY = N3.frac (-182178403039) (917333224737) := rfl
  have hInt2 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182178403039 : Int) * (-182178403039 : Int) * (841500245206383348719169 : Int) = (33188970533840324435521 : Int) * 917333224737 * 917333224737 := rfl
  have hBridge6 : (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) = N3.frac (33188970533840324435521) (841500245206383348719169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P08LogY ^ 2) = (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) := pow_two q11EdgeS000G007082P08LogY
  have hBridge8 : (q11EdgeS000G007082P08LogY ^ 2) = N3.frac (33188970533840324435521) (841500245206383348719169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33188970533840324435521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 841500245206383348719169 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH6)) = q11EdgeS000G007082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P08LogY ^ 2) 5 0 q11EdgeS000G007082P08LogH6 q11EdgeS000G007082P08LogH5 q11EdgeS000G007082P08LogH6_exact hBridge32
theorem q11EdgeS000G007082P08LogH4_exact : hsum (q11EdgeS000G007082P08LogY ^ 2) 4 2 = q11EdgeS000G007082P08LogH4 := by
  have hBridge1 : q11EdgeS000G007082P08LogY = N3.frac (-182178403039) (917333224737) := rfl
  have hInt2 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182178403039 : Int) * (-182178403039 : Int) * (841500245206383348719169 : Int) = (33188970533840324435521 : Int) * 917333224737 * 917333224737 := rfl
  have hBridge6 : (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) = N3.frac (33188970533840324435521) (841500245206383348719169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P08LogY ^ 2) = (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) := pow_two q11EdgeS000G007082P08LogY
  have hBridge8 : (q11EdgeS000G007082P08LogY ^ 2) = N3.frac (33188970533840324435521) (841500245206383348719169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P08LogH4 = N3.frac (353896423410177027993724) (3085500899090072278636953) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9256502697270216835910859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33188970533840324435521 : Int) * (1 : Int) * (9256502697270216835910859 : Int) = (33188970533840324435521 : Int) * 841500245206383348719169 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH5) = N3.frac (33188970533840324435521) (9256502697270216835910859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9256502697270216835910859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3085500899090072278636953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9256502697270216835910859 + (33188970533840324435521 : Int) * 9) * (3085500899090072278636953 : Int) = (353896423410177027993724 : Int) * 9 * 9256502697270216835910859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH5)) = N3.frac (353896423410177027993724) (3085500899090072278636953) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3085500899090072278636953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3085500899090072278636953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353896423410177027993724 : Int) * 3085500899090072278636953 = (353896423410177027993724 : Int) * 3085500899090072278636953 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH5)) = q11EdgeS000G007082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P08LogY ^ 2) 4 1 q11EdgeS000G007082P08LogH5 q11EdgeS000G007082P08LogH4 q11EdgeS000G007082P08LogH5_exact hBridge32
theorem q11EdgeS000G007082P08LogH3_exact : hsum (q11EdgeS000G007082P08LogY ^ 2) 3 3 = q11EdgeS000G007082P08LogH3 := by
  have hBridge1 : q11EdgeS000G007082P08LogY = N3.frac (-182178403039) (917333224737) := rfl
  have hInt2 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182178403039 : Int) * (-182178403039 : Int) * (841500245206383348719169 : Int) = (33188970533840324435521 : Int) * 917333224737 * 917333224737 := rfl
  have hBridge6 : (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) = N3.frac (33188970533840324435521) (841500245206383348719169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P08LogY ^ 2) = (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) := pow_two q11EdgeS000G007082P08LogY
  have hBridge8 : (q11EdgeS000G007082P08LogY ^ 2) = N3.frac (33188970533840324435521) (841500245206383348719169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P08LogH3 = N3.frac (2678667968948955019537346040439089223961717543485) (18175148342181684752996440574547934990495919964399) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P08LogH4 = N3.frac (353896423410177027993724) (3085500899090072278636953) := rfl
  have hInt19 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3085500899090072278636953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2596449763168812107570920082078276427213702852057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33188970533840324435521 : Int) * (353896423410177027993724 : Int) * (2596449763168812107570920082078276427213702852057 : Int) = (11745457968591844566632279765830399535430670204 : Int) * 841500245206383348719169 * 3085500899090072278636953 := rfl
  have hBridge23 : ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH4) = N3.frac (11745457968591844566632279765830399535430670204) (2596449763168812107570920082078276427213702852057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2596449763168812107570920082078276427213702852057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18175148342181684752996440574547934990495919964399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2596449763168812107570920082078276427213702852057 + (11745457968591844566632279765830399535430670204 : Int) * 7) * (18175148342181684752996440574547934990495919964399 : Int) = (2678667968948955019537346040439089223961717543485 : Int) * 7 * 2596449763168812107570920082078276427213702852057 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH4)) = N3.frac (2678667968948955019537346040439089223961717543485) (18175148342181684752996440574547934990495919964399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18175148342181684752996440574547934990495919964399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18175148342181684752996440574547934990495919964399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2678667968948955019537346040439089223961717543485 : Int) * 18175148342181684752996440574547934990495919964399 = (2678667968948955019537346040439089223961717543485 : Int) * 18175148342181684752996440574547934990495919964399 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH4)) = q11EdgeS000G007082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P08LogY ^ 2) 3 2 q11EdgeS000G007082P08LogH4 q11EdgeS000G007082P08LogH3 q11EdgeS000G007082P08LogH4_exact hBridge32
theorem q11EdgeS000G007082P08LogH2_exact : hsum (q11EdgeS000G007082P08LogY ^ 2) 2 4 = q11EdgeS000G007082P08LogH2 := by
  have hBridge1 : q11EdgeS000G007082P08LogY = N3.frac (-182178403039) (917333224737) := rfl
  have hInt2 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182178403039 : Int) * (-182178403039 : Int) * (841500245206383348719169 : Int) = (33188970533840324435521 : Int) * 917333224737 * 917333224737 := rfl
  have hBridge6 : (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) = N3.frac (33188970533840324435521) (841500245206383348719169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P08LogY ^ 2) = (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) := pow_two q11EdgeS000G007082P08LogY
  have hBridge8 : (q11EdgeS000G007082P08LogY ^ 2) = N3.frac (33188970533840324435521) (841500245206383348719169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P08LogH2 = N3.frac (15738902948065223418853991365370510031099501418733618756375405069709517856) (76471958933041397662431891046562232693661664514620548897638333463644322155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P08LogH3 = N3.frac (2678667968948955019537346040439089223961717543485) (18175148342181684752996440574547934990495919964399) := rfl
  have hInt19 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18175148342181684752996440574547934990495919964399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15294391786608279532486378209312446538732332902924109779527666692728864431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33188970533840324435521 : Int) * (2678667968948955019537346040439089223961717543485 : Int) * (15294391786608279532486378209312446538732332902924109779527666692728864431 : Int) = (88902232291388777273522631211612698473433703161901795369547675396130685 : Int) * 841500245206383348719169 * 18175148342181684752996440574547934990495919964399 := rfl
  have hBridge23 : ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH3) = N3.frac (88902232291388777273522631211612698473433703161901795369547675396130685) (15294391786608279532486378209312446538732332902924109779527666692728864431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15294391786608279532486378209312446538732332902924109779527666692728864431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76471958933041397662431891046562232693661664514620548897638333463644322155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15294391786608279532486378209312446538732332902924109779527666692728864431 + (88902232291388777273522631211612698473433703161901795369547675396130685 : Int) * 5) * (76471958933041397662431891046562232693661664514620548897638333463644322155 : Int) = (15738902948065223418853991365370510031099501418733618756375405069709517856 : Int) * 5 * 15294391786608279532486378209312446538732332902924109779527666692728864431 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH3)) = N3.frac (15738902948065223418853991365370510031099501418733618756375405069709517856) (76471958933041397662431891046562232693661664514620548897638333463644322155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76471958933041397662431891046562232693661664514620548897638333463644322155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76471958933041397662431891046562232693661664514620548897638333463644322155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15738902948065223418853991365370510031099501418733618756375405069709517856 : Int) * 76471958933041397662431891046562232693661664514620548897638333463644322155 = (15738902948065223418853991365370510031099501418733618756375405069709517856 : Int) * 76471958933041397662431891046562232693661664514620548897638333463644322155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH3)) = q11EdgeS000G007082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P08LogY ^ 2) 2 3 q11EdgeS000G007082P08LogH3 q11EdgeS000G007082P08LogH2 q11EdgeS000G007082P08LogH3_exact hBridge32
theorem q11EdgeS000G007082P08LogH1_exact : hsum (q11EdgeS000G007082P08LogY ^ 2) 1 5 = q11EdgeS000G007082P08LogH1 := by
  have hBridge1 : q11EdgeS000G007082P08LogY = N3.frac (-182178403039) (917333224737) := rfl
  have hInt2 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182178403039 : Int) * (-182178403039 : Int) * (841500245206383348719169 : Int) = (33188970533840324435521 : Int) * 917333224737 * 917333224737 := rfl
  have hBridge6 : (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) = N3.frac (33188970533840324435521) (841500245206383348719169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P08LogY ^ 2) = (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) := pow_two q11EdgeS000G007082P08LogY
  have hBridge8 : (q11EdgeS000G007082P08LogY ^ 2) = N3.frac (33188970533840324435521) (841500245206383348719169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P08LogH1 = N3.frac (21972748717367247212744198453564571401131337968719266992181576948065928035885740076580817090126041) (64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P08LogH2 = N3.frac (15738902948065223418853991365370510031099501418733618756375405069709517856) (76471958933041397662431891046562232693661664514620548897638333463644322155) := rfl
  have hInt19 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76471958933041397662431891046562232693661664514620548897638333463644322155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33188970533840324435521 : Int) * (15738902948065223418853991365370510031099501418733618756375405069709517856 : Int) * (64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195 : Int) = (522357986178309314145959347703257524092165048086245323766481291580644779277592709495784270162976 : Int) * 841500245206383348719169 * 76471958933041397662431891046562232693661664514620548897638333463644322155 := rfl
  have hBridge23 : ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH2) = N3.frac (522357986178309314145959347703257524092165048086245323766481291580644779277592709495784270162976) (64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195 + (522357986178309314145959347703257524092165048086245323766481291580644779277592709495784270162976 : Int) * 3) * (64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195 : Int) = (21972748717367247212744198453564571401131337968719266992181576948065928035885740076580817090126041 : Int) * 3 * 64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH2)) = N3.frac (21972748717367247212744198453564571401131337968719266992181576948065928035885740076580817090126041) (64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21972748717367247212744198453564571401131337968719266992181576948065928035885740076580817090126041 : Int) * 64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195 = (21972748717367247212744198453564571401131337968719266992181576948065928035885740076580817090126041 : Int) * 64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH2)) = q11EdgeS000G007082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P08LogY ^ 2) 1 4 q11EdgeS000G007082P08LogH2 q11EdgeS000G007082P08LogH1 q11EdgeS000G007082P08LogH2_exact hBridge32
theorem q11EdgeS000G007082P08LogH0_exact : hsum (q11EdgeS000G007082P08LogY ^ 2) 0 6 = q11EdgeS000G007082P08LogH0 := by
  have hBridge1 : q11EdgeS000G007082P08LogY = N3.frac (-182178403039) (917333224737) := rfl
  have hInt2 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182178403039 : Int) * (-182178403039 : Int) * (841500245206383348719169 : Int) = (33188970533840324435521 : Int) * 917333224737 * 917333224737 := rfl
  have hBridge6 : (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) = N3.frac (33188970533840324435521) (841500245206383348719169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P08LogY ^ 2) = (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) := pow_two q11EdgeS000G007082P08LogY
  have hBridge8 : (q11EdgeS000G007082P08LogY ^ 2) = N3.frac (33188970533840324435521) (841500245206383348719169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P08LogH0 = N3.frac (54880780089932850910938661313283610468366417613665967909219755385726107692818310954278458512258298771529825645610979981316) (54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P08LogH1 = N3.frac (21972748717367247212744198453564571401131337968719266992181576948065928035885740076580817090126041) (64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195) := rfl
  have hInt19 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33188970533840324435521 : Int) * (21972748717367247212744198453564571401131337968719266992181576948065928035885740076580817090126041 : Int) * (54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955 : Int) = (729252909728179350745859993325361658207781748299667819592221391505354028093529520865986594558362082437946968186067502361 : Int) * 841500245206383348719169 * 64351172193566813695794717317583941631117518761899065005245286969455849769824442101255098459889195 := rfl
  have hBridge23 : ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH1) = N3.frac (729252909728179350745859993325361658207781748299667819592221391505354028093529520865986594558362082437946968186067502361) (54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955 + (729252909728179350745859993325361658207781748299667819592221391505354028093529520865986594558362082437946968186067502361 : Int) * 1) * (54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955 : Int) = (54880780089932850910938661313283610468366417613665967909219755385726107692818310954278458512258298771529825645610979981316 : Int) * 1 * 54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH1)) = N3.frac (54880780089932850910938661313283610468366417613665967909219755385726107692818310954278458512258298771529825645610979981316) (54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54880780089932850910938661313283610468366417613665967909219755385726107692818310954278458512258298771529825645610979981316 : Int) * 54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955 = (54880780089932850910938661313283610468366417613665967909219755385726107692818310954278458512258298771529825645610979981316 : Int) * 54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P08LogY ^ 2) * q11EdgeS000G007082P08LogH1)) = q11EdgeS000G007082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P08LogY ^ 2) 0 5 q11EdgeS000G007082P08LogH1 q11EdgeS000G007082P08LogH0 q11EdgeS000G007082P08LogH1_exact hBridge32
theorem q11EdgeS000G007082P08LogP0_exact : (q11EdgeS000G007082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P08LogP0 := by
  have hBridge1 : q11EdgeS000G007082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G007082P08LogP1_exact : (q11EdgeS000G007082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P08LogP1 := by
  have hBridge1 : q11EdgeS000G007082P08LogP1 = N3.frac (33188970533840324435521) (841500245206383348719169) := rfl
  have hBridge2 : q11EdgeS000G007082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P08LogY = N3.frac (-182178403039) (917333224737) := rfl
  have hInt4 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182178403039 : Int) * (-182178403039 : Int) * (841500245206383348719169 : Int) = (33188970533840324435521 : Int) * 917333224737 * 917333224737 := rfl
  have hBridge8 : (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) = N3.frac (33188970533840324435521) (841500245206383348719169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P08LogY ^ 2) = (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) := pow_two q11EdgeS000G007082P08LogY
  have hBridge10 : (q11EdgeS000G007082P08LogY ^ 2) = N3.frac (33188970533840324435521) (841500245206383348719169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33188970533840324435521 : Int) * (841500245206383348719169 : Int) = (33188970533840324435521 : Int) * 1 * 841500245206383348719169 := rfl
  have hBridge15 : (q11EdgeS000G007082P08LogP0 * (q11EdgeS000G007082P08LogY ^ 2)) = N3.frac (33188970533840324435521) (841500245206383348719169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33188970533840324435521 : Int) * 841500245206383348719169 = (33188970533840324435521 : Int) * 841500245206383348719169 := rfl
  have hBridge19 : (q11EdgeS000G007082P08LogP0 * (q11EdgeS000G007082P08LogY ^ 2)) = q11EdgeS000G007082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P08LogY ^ 2) 0 q11EdgeS000G007082P08LogP0 q11EdgeS000G007082P08LogP1 q11EdgeS000G007082P08LogP0_exact hBridge19
theorem q11EdgeS000G007082P08LogP2_exact : (q11EdgeS000G007082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P08LogP2 := by
  have hBridge1 : q11EdgeS000G007082P08LogP2 = N3.frac (1101507765096121309947038800162319687286541441) (708122662682403302064796386021348116512828050561) := rfl
  have hBridge2 : q11EdgeS000G007082P08LogP1 = N3.frac (33188970533840324435521) (841500245206383348719169) := rfl
  have hBridge3 : q11EdgeS000G007082P08LogY = N3.frac (-182178403039) (917333224737) := rfl
  have hInt4 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182178403039 : Int) * (-182178403039 : Int) * (841500245206383348719169 : Int) = (33188970533840324435521 : Int) * 917333224737 * 917333224737 := rfl
  have hBridge8 : (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) = N3.frac (33188970533840324435521) (841500245206383348719169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P08LogY ^ 2) = (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) := pow_two q11EdgeS000G007082P08LogY
  have hBridge10 : (q11EdgeS000G007082P08LogY ^ 2) = N3.frac (33188970533840324435521) (841500245206383348719169) := hBridge9.trans hBridge8
  have hInt11 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (708122662682403302064796386021348116512828050561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33188970533840324435521 : Int) * (33188970533840324435521 : Int) * (708122662682403302064796386021348116512828050561 : Int) = (1101507765096121309947038800162319687286541441 : Int) * 841500245206383348719169 * 841500245206383348719169 := rfl
  have hBridge15 : (q11EdgeS000G007082P08LogP1 * (q11EdgeS000G007082P08LogY ^ 2)) = N3.frac (1101507765096121309947038800162319687286541441) (708122662682403302064796386021348116512828050561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (708122662682403302064796386021348116512828050561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (708122662682403302064796386021348116512828050561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1101507765096121309947038800162319687286541441 : Int) * 708122662682403302064796386021348116512828050561 = (1101507765096121309947038800162319687286541441 : Int) * 708122662682403302064796386021348116512828050561 := rfl
  have hBridge19 : (q11EdgeS000G007082P08LogP1 * (q11EdgeS000G007082P08LogY ^ 2)) = q11EdgeS000G007082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P08LogY ^ 2) 1 q11EdgeS000G007082P08LogP1 q11EdgeS000G007082P08LogP2 q11EdgeS000G007082P08LogP1_exact hBridge19
theorem q11EdgeS000G007082P08LogP3_exact : (q11EdgeS000G007082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P08LogP3 := by
  have hBridge1 : q11EdgeS000G007082P08LogP3 = N3.frac (36557908758571479959352026935282688180430685027225366229588698925761) (595885394283439462304664086077108306703857126087952329072506494521903809) := rfl
  have hBridge2 : q11EdgeS000G007082P08LogP2 = N3.frac (1101507765096121309947038800162319687286541441) (708122662682403302064796386021348116512828050561) := rfl
  have hBridge3 : q11EdgeS000G007082P08LogY = N3.frac (-182178403039) (917333224737) := rfl
  have hInt4 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182178403039 : Int) * (-182178403039 : Int) * (841500245206383348719169 : Int) = (33188970533840324435521 : Int) * 917333224737 * 917333224737 := rfl
  have hBridge8 : (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) = N3.frac (33188970533840324435521) (841500245206383348719169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P08LogY ^ 2) = (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) := pow_two q11EdgeS000G007082P08LogY
  have hBridge10 : (q11EdgeS000G007082P08LogY ^ 2) = N3.frac (33188970533840324435521) (841500245206383348719169) := hBridge9.trans hBridge8
  have hInt11 : (708122662682403302064796386021348116512828050561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595885394283439462304664086077108306703857126087952329072506494521903809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1101507765096121309947038800162319687286541441 : Int) * (33188970533840324435521 : Int) * (595885394283439462304664086077108306703857126087952329072506494521903809 : Int) = (36557908758571479959352026935282688180430685027225366229588698925761 : Int) * 708122662682403302064796386021348116512828050561 * 841500245206383348719169 := rfl
  have hBridge15 : (q11EdgeS000G007082P08LogP2 * (q11EdgeS000G007082P08LogY ^ 2)) = N3.frac (36557908758571479959352026935282688180430685027225366229588698925761) (595885394283439462304664086077108306703857126087952329072506494521903809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595885394283439462304664086077108306703857126087952329072506494521903809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595885394283439462304664086077108306703857126087952329072506494521903809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36557908758571479959352026935282688180430685027225366229588698925761 : Int) * 595885394283439462304664086077108306703857126087952329072506494521903809 = (36557908758571479959352026935282688180430685027225366229588698925761 : Int) * 595885394283439462304664086077108306703857126087952329072506494521903809 := rfl
  have hBridge19 : (q11EdgeS000G007082P08LogP2 * (q11EdgeS000G007082P08LogY ^ 2)) = q11EdgeS000G007082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P08LogY ^ 2) 2 q11EdgeS000G007082P08LogP2 q11EdgeS000G007082P08LogP3 q11EdgeS000G007082P08LogP2_exact hBridge19
theorem q11EdgeS000G007082P08LogP4_exact : (q11EdgeS000G007082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P08LogP4 := by
  have hBridge1 : q11EdgeS000G007082P08LogP4 = N3.frac (1213319356567051963586509260496091492104660005161370856538123143750622203113403931410356481) (501437705404416730097101693383770973748967678664148558482430807554201426777852795594195572414721) := rfl
  have hBridge2 : q11EdgeS000G007082P08LogP3 = N3.frac (36557908758571479959352026935282688180430685027225366229588698925761) (595885394283439462304664086077108306703857126087952329072506494521903809) := rfl
  have hBridge3 : q11EdgeS000G007082P08LogY = N3.frac (-182178403039) (917333224737) := rfl
  have hInt4 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182178403039 : Int) * (-182178403039 : Int) * (841500245206383348719169 : Int) = (33188970533840324435521 : Int) * 917333224737 * 917333224737 := rfl
  have hBridge8 : (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) = N3.frac (33188970533840324435521) (841500245206383348719169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P08LogY ^ 2) = (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) := pow_two q11EdgeS000G007082P08LogY
  have hBridge10 : (q11EdgeS000G007082P08LogY ^ 2) = N3.frac (33188970533840324435521) (841500245206383348719169) := hBridge9.trans hBridge8
  have hInt11 : (595885394283439462304664086077108306703857126087952329072506494521903809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (501437705404416730097101693383770973748967678664148558482430807554201426777852795594195572414721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36557908758571479959352026935282688180430685027225366229588698925761 : Int) * (33188970533840324435521 : Int) * (501437705404416730097101693383770973748967678664148558482430807554201426777852795594195572414721 : Int) = (1213319356567051963586509260496091492104660005161370856538123143750622203113403931410356481 : Int) * 595885394283439462304664086077108306703857126087952329072506494521903809 * 841500245206383348719169 := rfl
  have hBridge15 : (q11EdgeS000G007082P08LogP3 * (q11EdgeS000G007082P08LogY ^ 2)) = N3.frac (1213319356567051963586509260496091492104660005161370856538123143750622203113403931410356481) (501437705404416730097101693383770973748967678664148558482430807554201426777852795594195572414721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (501437705404416730097101693383770973748967678664148558482430807554201426777852795594195572414721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (501437705404416730097101693383770973748967678664148558482430807554201426777852795594195572414721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1213319356567051963586509260496091492104660005161370856538123143750622203113403931410356481 : Int) * 501437705404416730097101693383770973748967678664148558482430807554201426777852795594195572414721 = (1213319356567051963586509260496091492104660005161370856538123143750622203113403931410356481 : Int) * 501437705404416730097101693383770973748967678664148558482430807554201426777852795594195572414721 := rfl
  have hBridge19 : (q11EdgeS000G007082P08LogP3 * (q11EdgeS000G007082P08LogY ^ 2)) = q11EdgeS000G007082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P08LogY ^ 2) 3 q11EdgeS000G007082P08LogP3 q11EdgeS000G007082P08LogP4 q11EdgeS000G007082P08LogP3_exact hBridge19
theorem q11EdgeS000G007082P08LogP5_exact : (q11EdgeS000G007082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P08LogP5 := by
  have hBridge1 : q11EdgeS000G007082P08LogP5 = N3.frac (40268820373241989561566355708624309534110780290813984314619593320599662002535331478528474946345844384309708961601) (421959952053542895274229620674999341377859500249607533165928836318603275309543751429188092865194311863053600083830486849) := rfl
  have hBridge2 : q11EdgeS000G007082P08LogP4 = N3.frac (1213319356567051963586509260496091492104660005161370856538123143750622203113403931410356481) (501437705404416730097101693383770973748967678664148558482430807554201426777852795594195572414721) := rfl
  have hBridge3 : q11EdgeS000G007082P08LogY = N3.frac (-182178403039) (917333224737) := rfl
  have hInt4 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182178403039 : Int) * (-182178403039 : Int) * (841500245206383348719169 : Int) = (33188970533840324435521 : Int) * 917333224737 * 917333224737 := rfl
  have hBridge8 : (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) = N3.frac (33188970533840324435521) (841500245206383348719169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P08LogY ^ 2) = (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) := pow_two q11EdgeS000G007082P08LogY
  have hBridge10 : (q11EdgeS000G007082P08LogY ^ 2) = N3.frac (33188970533840324435521) (841500245206383348719169) := hBridge9.trans hBridge8
  have hInt11 : (501437705404416730097101693383770973748967678664148558482430807554201426777852795594195572414721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421959952053542895274229620674999341377859500249607533165928836318603275309543751429188092865194311863053600083830486849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1213319356567051963586509260496091492104660005161370856538123143750622203113403931410356481 : Int) * (33188970533840324435521 : Int) * (421959952053542895274229620674999341377859500249607533165928836318603275309543751429188092865194311863053600083830486849 : Int) = (40268820373241989561566355708624309534110780290813984314619593320599662002535331478528474946345844384309708961601 : Int) * 501437705404416730097101693383770973748967678664148558482430807554201426777852795594195572414721 * 841500245206383348719169 := rfl
  have hBridge15 : (q11EdgeS000G007082P08LogP4 * (q11EdgeS000G007082P08LogY ^ 2)) = N3.frac (40268820373241989561566355708624309534110780290813984314619593320599662002535331478528474946345844384309708961601) (421959952053542895274229620674999341377859500249607533165928836318603275309543751429188092865194311863053600083830486849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421959952053542895274229620674999341377859500249607533165928836318603275309543751429188092865194311863053600083830486849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421959952053542895274229620674999341377859500249607533165928836318603275309543751429188092865194311863053600083830486849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40268820373241989561566355708624309534110780290813984314619593320599662002535331478528474946345844384309708961601 : Int) * 421959952053542895274229620674999341377859500249607533165928836318603275309543751429188092865194311863053600083830486849 = (40268820373241989561566355708624309534110780290813984314619593320599662002535331478528474946345844384309708961601 : Int) * 421959952053542895274229620674999341377859500249607533165928836318603275309543751429188092865194311863053600083830486849 := rfl
  have hBridge19 : (q11EdgeS000G007082P08LogP4 * (q11EdgeS000G007082P08LogY ^ 2)) = q11EdgeS000G007082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P08LogY ^ 2) 4 q11EdgeS000G007082P08LogP4 q11EdgeS000G007082P08LogP5 q11EdgeS000G007082P08LogP4_exact hBridge19
theorem q11EdgeS000G007082P08LogP6_exact : (q11EdgeS000G007082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P08LogP6 := by
  have hBridge1 : q11EdgeS000G007082P08LogP6 = N3.frac (1336480692800037326986360488348786765232508464290172515944792997412621461916884380685772772091254048338871520716270781475730155389429121) (355079403120330107421463742730972288831456233078198478387469418730484987019368731594443854970668659104197497229297422778897189064054877848708481) := rfl
  have hBridge2 : q11EdgeS000G007082P08LogP5 = N3.frac (40268820373241989561566355708624309534110780290813984314619593320599662002535331478528474946345844384309708961601) (421959952053542895274229620674999341377859500249607533165928836318603275309543751429188092865194311863053600083830486849) := rfl
  have hBridge3 : q11EdgeS000G007082P08LogY = N3.frac (-182178403039) (917333224737) := rfl
  have hInt4 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182178403039 : Int) * (-182178403039 : Int) * (841500245206383348719169 : Int) = (33188970533840324435521 : Int) * 917333224737 * 917333224737 := rfl
  have hBridge8 : (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) = N3.frac (33188970533840324435521) (841500245206383348719169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P08LogY ^ 2) = (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) := pow_two q11EdgeS000G007082P08LogY
  have hBridge10 : (q11EdgeS000G007082P08LogY ^ 2) = N3.frac (33188970533840324435521) (841500245206383348719169) := hBridge9.trans hBridge8
  have hInt11 : (421959952053542895274229620674999341377859500249607533165928836318603275309543751429188092865194311863053600083830486849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (355079403120330107421463742730972288831456233078198478387469418730484987019368731594443854970668659104197497229297422778897189064054877848708481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40268820373241989561566355708624309534110780290813984314619593320599662002535331478528474946345844384309708961601 : Int) * (33188970533840324435521 : Int) * (355079403120330107421463742730972288831456233078198478387469418730484987019368731594443854970668659104197497229297422778897189064054877848708481 : Int) = (1336480692800037326986360488348786765232508464290172515944792997412621461916884380685772772091254048338871520716270781475730155389429121 : Int) * 421959952053542895274229620674999341377859500249607533165928836318603275309543751429188092865194311863053600083830486849 * 841500245206383348719169 := rfl
  have hBridge15 : (q11EdgeS000G007082P08LogP5 * (q11EdgeS000G007082P08LogY ^ 2)) = N3.frac (1336480692800037326986360488348786765232508464290172515944792997412621461916884380685772772091254048338871520716270781475730155389429121) (355079403120330107421463742730972288831456233078198478387469418730484987019368731594443854970668659104197497229297422778897189064054877848708481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (355079403120330107421463742730972288831456233078198478387469418730484987019368731594443854970668659104197497229297422778897189064054877848708481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (355079403120330107421463742730972288831456233078198478387469418730484987019368731594443854970668659104197497229297422778897189064054877848708481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1336480692800037326986360488348786765232508464290172515944792997412621461916884380685772772091254048338871520716270781475730155389429121 : Int) * 355079403120330107421463742730972288831456233078198478387469418730484987019368731594443854970668659104197497229297422778897189064054877848708481 = (1336480692800037326986360488348786765232508464290172515944792997412621461916884380685772772091254048338871520716270781475730155389429121 : Int) * 355079403120330107421463742730972288831456233078198478387469418730484987019368731594443854970668659104197497229297422778897189064054877848708481 := rfl
  have hBridge19 : (q11EdgeS000G007082P08LogP5 * (q11EdgeS000G007082P08LogY ^ 2)) = q11EdgeS000G007082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P08LogY ^ 2) 5 q11EdgeS000G007082P08LogP5 q11EdgeS000G007082P08LogP6 q11EdgeS000G007082P08LogP5_exact hBridge19
def q11EdgeS000G007082P08LogPositive : QI := ⟨((159762839685 : Rat) / 549755813888), ((319525682795 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082P08LogPositive_exact : logPos q11EdgeS000G007082P08LogArgument q11EdgeS000G007082P08LogK = q11EdgeS000G007082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G007082P08LogArgument q11EdgeS000G007082P08LogK q11EdgeS000G007082P08LogDown q11EdgeS000G007082P08LogUp q11EdgeS000G007082P08LogY q11EdgeS000G007082P08LogH0 q11EdgeS000G007082P08LogP6 q11EdgeS000G007082P08LogPositive
    q11EdgeS000G007082P08LogDown_exact q11EdgeS000G007082P08LogUp_exact q11EdgeS000G007082P08LogY_exact q11EdgeS000G007082P08LogH0_exact q11EdgeS000G007082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P08LogDown = N3.frac (367577410849) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G007082P08LogUp = N3.frac (735154821699) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G007082P08LogY = N3.frac (-182178403039) (917333224737) := rfl
  have hBridge7 : q11EdgeS000G007082P08LogH0 = N3.frac (54880780089932850910938661313283610468366417613665967909219755385726107692818310954278458512258298771529825645610979981316) (54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955) := rfl
  have hBridge8 : q11EdgeS000G007082P08LogP6 = N3.frac (1336480692800037326986360488348786765232508464290172515944792997412621461916884380685772772091254048338871520716270781475730155389429121) (355079403120330107421463742730972288831456233078198478387469418730484987019368731594443854970668659104197497229297422778897189064054877848708481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367577410849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367577410848 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G007082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917333224737 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917333224736 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182178403039 : Int) * 1 < (0 : Int) * 917333224737 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182178403038 rfl
  have hBridge16 : q11EdgeS000G007082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G007082P08LogY) = N3.frac (182178403039) (917333224737) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182178403039) (917333224737))
  have hInt18 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49674995052650455873983615436290850499226214762905412634944477884143613880712494275909768102498137390945392039239765567499782797909835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182178403039 : Int) * (54880780089932850910938661313283610468366417613665967909219755385726107692818310954278458512258298771529825645610979981316 : Int) * (49674995052650455873983615436290850499226214762905412634944477884143613880712494275909768102498137390945392039239765567499782797909835 : Int) = (-9998092874318513579699281734538498632419136787955027296083876760681801754926972658827769716281832675672239155075515492439946937619324 : Int) * 917333224737 * 54151527180204671560192801319958248810158635865366300089627533994220753664724781433412471917699936689091878677424912478955 := rfl
  have hBridge22 : (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogH0) = N3.frac (-9998092874318513579699281734538498632419136787955027296083876760681801754926972658827769716281832675672239155075515492439946937619324) (49674995052650455873983615436290850499226214762905412634944477884143613880712494275909768102498137390945392039239765567499782797909835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (49674995052650455873983615436290850499226214762905412634944477884143613880712494275909768102498137390945392039239765567499782797909835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49674995052650455873983615436290850499226214762905412634944477884143613880712494275909768102498137390945392039239765567499782797909835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9998092874318513579699281734538498632419136787955027296083876760681801754926972658827769716281832675672239155075515492439946937619324 : Int) * (49674995052650455873983615436290850499226214762905412634944477884143613880712494275909768102498137390945392039239765567499782797909835 : Int) = (-19996185748637027159398563469076997264838273575910054592167753521363603509853945317655539432563665351344478310151030984879893875238648 : Int) * 1 * 49674995052650455873983615436290850499226214762905412634944477884143613880712494275909768102498137390945392039239765567499782797909835 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogH0)) = N3.frac (-19996185748637027159398563469076997264838273575910054592167753521363603509853945317655539432563665351344478310151030984879893875238648) (49674995052650455873983615436290850499226214762905412634944477884143613880712494275909768102498137390945392039239765567499782797909835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (355079403120330107421463742730972288831456233078198478387469418730484987019368731594443854970668659104197497229297422778897189064054877848708481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325726133902061597484880951088128152761145515773302498069703921657006741830443104431596597152337027605193243825876027550648998196714231950090380086370894497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182178403039 : Int) * (1336480692800037326986360488348786765232508464290172515944792997412621461916884380685772772091254048338871520716270781475730155389429121 : Int) * (325726133902061597484880951088128152761145515773302498069703921657006741830443104431596597152337027605193243825876027550648998196714231950090380086370894497 : Int) = (243477918306767145589965412302150138923196999552433987656631152556061436874635552223736619287212770905219324351487616392745063445341516405661498719 : Int) * 917333224737 * 355079403120330107421463742730972288831456233078198478387469418730484987019368731594443854970668659104197497229297422778897189064054877848708481 := rfl
  have hBridge32 : ((-q11EdgeS000G007082P08LogY) * q11EdgeS000G007082P08LogP6) = N3.frac (243477918306767145589965412302150138923196999552433987656631152556061436874635552223736619287212770905219324351487616392745063445341516405661498719) (325726133902061597484880951088128152761145515773302498069703921657006741830443104431596597152337027605193243825876027550648998196714231950090380086370894497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917333224737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182178403039 : Int) * (-182178403039 : Int) * (841500245206383348719169 : Int) = (33188970533840324435521 : Int) * 917333224737 * 917333224737 := rfl
  have hBridge37 : (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) = N3.frac (33188970533840324435521) (841500245206383348719169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G007082P08LogY ^ 2) = (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogY) := pow_two q11EdgeS000G007082P08LogY
  have hBridge39 : (q11EdgeS000G007082P08LogY ^ 2) = N3.frac (33188970533840324435521) (841500245206383348719169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 841500245206383348719169 - (33188970533840324435521 : Int) * 1) * (841500245206383348719169 : Int) = (808311274672543024283648 : Int) * 1 * 841500245206383348719169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G007082P08LogY ^ 2)) = N3.frac (808311274672543024283648) (841500245206383348719169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (325726133902061597484880951088128152761145515773302498069703921657006741830443104431596597152337027605193243825876027550648998196714231950090380086370894497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (841500245206383348719169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (312879417431377858193495606131917065152931767470827667487558709940303199841007267026358359446084795202089862974119185087764672091419046742229322347812225024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (808311274672543024283648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (243477918306767145589965412302150138923196999552433987656631152556061436874635552223736619287212770905219324351487616392745063445341516405661498719 : Int) * 841500245206383348719169 * (312879417431377858193495606131917065152931767470827667487558709940303199841007267026358359446084795202089862974119185087764672091419046742229322347812225024 : Int) = (243477918306767145589965412302150138923196999552433987656631152556061436874635552223736619287212770905219324351487616392745063445341516405661498719 : Int) * 325726133902061597484880951088128152761145515773302498069703921657006741830443104431596597152337027605193243825876027550648998196714231950090380086370894497 * (808311274672543024283648 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G007082P08LogY) * q11EdgeS000G007082P08LogP6) / ((1 : Rat) - (q11EdgeS000G007082P08LogY ^ 2))) = N3.frac (243477918306767145589965412302150138923196999552433987656631152556061436874635552223736619287212770905219324351487616392745063445341516405661498719) (312879417431377858193495606131917065152931767470827667487558709940303199841007267026358359446084795202089862974119185087764672091419046742229322347812225024) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (312879417431377858193495606131917065152931767470827667487558709940303199841007267026358359446084795202089862974119185087764672091419046742229322347812225024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (156439708715688929096747803065958532576465883735413833743779354970151599920503633513179179723042397601044931487059592543882336045709523371114661173906112512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (243477918306767145589965412302150138923196999552433987656631152556061436874635552223736619287212770905219324351487616392745063445341516405661498719 : Int) * (156439708715688929096747803065958532576465883735413833743779354970151599920503633513179179723042397601044931487059592543882336045709523371114661173906112512 : Int) = (243477918306767145589965412302150138923196999552433987656631152556061436874635552223736619287212770905219324351487616392745063445341516405661498719 : Int) * 1 * 312879417431377858193495606131917065152931767470827667487558709940303199841007267026358359446084795202089862974119185087764672091419046742229322347812225024 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G007082P08LogY) * q11EdgeS000G007082P08LogP6) / ((1 : Rat) - (q11EdgeS000G007082P08LogY ^ 2)))) = N3.frac (243477918306767145589965412302150138923196999552433987656631152556061436874635552223736619287212770905219324351487616392745063445341516405661498719) (156439708715688929096747803065958532576465883735413833743779354970151599920503633513179179723042397601044931487059592543882336045709523371114661173906112512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G007082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G007082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G007082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G007082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((735154821699 : Int) * 549755813888 - (367577410849 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G007082P08LogUp - q11EdgeS000G007082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735154821698 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367577410849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (735154821698 : Int) = (1 : Int) * 1099511627776 * (367577410849 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G007082P08LogUp - q11EdgeS000G007082P08LogDown) / q11EdgeS000G007082P08LogDown) = N3.frac (1) (735154821698) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (49674995052650455873983615436290850499226214762905412634944477884143613880712494275909768102498137390945392039239765567499782797909835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (156439708715688929096747803065958532576465883735413833743779354970151599920503633513179179723042397601044931487059592543882336045709523371114661173906112512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-19996185748637027159398563469076997264838273575910054592167753521363603509853945317655539432563665351344478310151030984879893875238648 : Int) * 156439708715688929096747803065958532576465883735413833743779354970151599920503633513179179723042397601044931487059592543882336045709523371114661173906112512 - (243477918306767145589965412302150138923196999552433987656631152556061436874635552223736619287212770905219324351487616392745063445341516405661498719 : Int) * 49674995052650455873983615436290850499226214762905412634944477884143613880712494275909768102498137390945392039239765567499782797909835) * (5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920 : Int) = (-2204064880031236380415756749854369790533527354809422998698374417243825349069146593228937059083852909785840103404758640364514475694098633228158963132049368061 : Int) * 49674995052650455873983615436290850499226214762905412634944477884143613880712494275909768102498137390945392039239765567499782797909835 * 156439708715688929096747803065958532576465883735413833743779354970151599920503633513179179723042397601044931487059592543882336045709523371114661173906112512 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P08LogY) * q11EdgeS000G007082P08LogP6) / ((1 : Rat) - (q11EdgeS000G007082P08LogY ^ 2))))) = N3.frac (-2204064880031236380415756749854369790533527354809422998698374417243825349069146593228937059083852909785840103404758640364514475694098633228158963132049368061) (5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G007082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (522173862938796283568017302256445755021696656297634523490169279475718116494906155868651513128898994067818889813145231155002761993392307089711488827392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2204064880031236380415756749854369790533527354809422998698374417243825349069146593228937059083852909785840103404758640364514475694098633228158963132049368061 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920) * (522173862938796283568017302256445755021696656297634523490169279475718116494906155868651513128898994067818889813145231155002761993392307089711488827392000000000000000000000 : Int) = (151747334080240684678385725827921094070808736449493598733780938102298247676866248377941167207469347108708376092517238693987190048201851641694494511807656189653604240072339 : Int) * 5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P08LogY) * q11EdgeS000G007082P08LogP6) / ((1 : Rat) - (q11EdgeS000G007082P08LogY ^ 2))))) + ((q11EdgeS000G007082P08LogK : Rat) * L2.lo)) = N3.frac (151747334080240684678385725827921094070808736449493598733780938102298247676866248377941167207469347108708376092517238693987190048201851641694494511807656189653604240072339) (522173862938796283568017302256445755021696656297634523490169279475718116494906155868651513128898994067818889813145231155002761993392307089711488827392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (49674995052650455873983615436290850499226214762905412634944477884143613880712494275909768102498137390945392039239765567499782797909835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (156439708715688929096747803065958532576465883735413833743779354970151599920503633513179179723042397601044931487059592543882336045709523371114661173906112512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-19996185748637027159398563469076997264838273575910054592167753521363603509853945317655539432563665351344478310151030984879893875238648 : Int) * 156439708715688929096747803065958532576465883735413833743779354970151599920503633513179179723042397601044931487059592543882336045709523371114661173906112512 + (243477918306767145589965412302150138923196999552433987656631152556061436874635552223736619287212770905219324351487616392745063445341516405661498719 : Int) * 49674995052650455873983615436290850499226214762905412634944477884143613880712494275909768102498137390945392039239765567499782797909835) * (5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920 : Int) = (-2204064862987782098942056558556790929383017630185633030027995281279644670144846012004448403422289559680946140039405935760381328201944192054252814735744457731 : Int) * 49674995052650455873983615436290850499226214762905412634944477884143613880712494275909768102498137390945392039239765567499782797909835 * 156439708715688929096747803065958532576465883735413833743779354970151599920503633513179179723042397601044931487059592543882336045709523371114661173906112512 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P08LogY) * q11EdgeS000G007082P08LogP6) / ((1 : Rat) - (q11EdgeS000G007082P08LogY ^ 2))))) = N3.frac (-2204064862987782098942056558556790929383017630185633030027995281279644670144846012004448403422289559680946140039405935760381328201944192054252814735744457731) (5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735154821698 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2204064862987782098942056558556790929383017630185633030027995281279644670144846012004448403422289559680946140039405935760381328201944192054252814735744457731 : Int) * 735154821698 + (1 : Int) * 5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920) * (5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920 : Int) = (-2204064862980334157850678679071179267691484481987063073988575314168367111944240033290211482121566837191444811422852327894300739105852784428799684781472242691 : Int) * 5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920 * 735154821698 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P08LogY) * q11EdgeS000G007082P08LogP6) / ((1 : Rat) - (q11EdgeS000G007082P08LogY ^ 2))))) + ((q11EdgeS000G007082P08LogUp - q11EdgeS000G007082P08LogDown) / q11EdgeS000G007082P08LogDown)) = N3.frac (-2204064862980334157850678679071179267691484481987063073988575314168367111944240033290211482121566837191444811422852327894300739105852784428799684781472242691) (5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G007082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (522173862938796283568017302256445755021696656297634523490169279475718116494906155868651513128898994067818889813145231155002761993392307089711488827392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2204064862980334157850678679071179267691484481987063073988575314168367111944240033290211482121566837191444811422852327894300739105852784428799684781472242691 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920) * (522173862938796283568017302256445755021696656297634523490169279475718116494906155868651513128898994067818889813145231155002761993392307089711488827392000000000000000000000 : Int) = (151747335706341436800363861946642067596850630020361945267553922512221583830463015551963925973596332636448526856239925116931288443577383271103822983199044003983611139055981 : Int) * 5475389805049112518386173107308548640176305930739484181032277423955305997217627172961271290306483916036572602047085739035881761599833317989013141086713937920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P08LogY) * q11EdgeS000G007082P08LogP6) / ((1 : Rat) - (q11EdgeS000G007082P08LogY ^ 2))))) + ((q11EdgeS000G007082P08LogUp - q11EdgeS000G007082P08LogDown) / q11EdgeS000G007082P08LogDown)) + ((q11EdgeS000G007082P08LogK : Rat) * L2.hi)) = N3.frac (151747335706341436800363861946642067596850630020361945267553922512221583830463015551963925973596332636448526856239925116931288443577383271103822983199044003983611139055981) (522173862938796283568017302256445755021696656297634523490169279475718116494906155868651513128898994067818889813145231155002761993392307089711488827392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (522173862938796283568017302256445755021696656297634523490169279475718116494906155868651513128898994067818889813145231155002761993392307089711488827392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319525679370 : Int) * 522173862938796283568017302256445755021696656297634523490169279475718116494906155868651513128898994067818889813145231155002761993392307089711488827392000000000000000000000 ≤ (151747334080240684678385725827921094070808736449493598733780938102298247676866248377941167207469347108708376092517238693987190048201851641694494511807656189653604240072339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 457767771490736341655303577021522824785429512509089191076018118171926614338425189556088685490475200704829148488640373425593426605040566708541044002356167587232941881688064 rfl
  have hInt115 : (151747334080240684678385725827921094070808736449493598733780938102298247676866248377941167207469347108708376092517238693987190048201851641694494511807656189653604240072339 : Int) * 1099511627776 < ((319525679370 : Int)+1) * 522173862938796283568017302256445755021696656297634523490169279475718116494906155868651513128898994067818889813145231155002761993392307089711488827392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64406091448059941912713725234922930236267143788545332414151161303791502156480966312562827638423793362989741324504857729409335388351740381170444825035832412767058118311935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P08LogY) * q11EdgeS000G007082P08LogP6) / ((1 : Rat) - (q11EdgeS000G007082P08LogY ^ 2))))) + ((q11EdgeS000G007082P08LogK : Rat) * L2.lo))) = N3.frac (319525679370) 1099511627776 := root129_rdn_cert (319525679370 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (522173862938796283568017302256445755021696656297634523490169279475718116494906155868651513128898994067818889813145231155002761993392307089711488827392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319525682795 : Int)-1) * 522173862938796283568017302256445755021696656297634523490169279475718116494906155868651513128898994067818889813145231155002761993392307089711488827392000000000000000000000 < (151747335706341436800363861946642067596850630020361945267553922512221583830463015551963925973596332636448526856239925116931288443577383271103822983199044003983611139055981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451145962466327953741457039720982356970883260550862208144683374922707968420794448307762880865887081465330946630249319648196773883005432515009962333824911930047157298528255 rfl
  have hInt119 : (151747335706341436800363861946642067596850630020361945267553922512221583830463015551963925973596332636448526856239925116931288443577383271103822983199044003983611139055981 : Int) * 1099511627776 ≤ (319525682795 : Int) * 522173862938796283568017302256445755021696656297634523490169279475718116494906155868651513128898994067818889813145231155002761993392307089711488827392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71027900472468329826560262535463398050813395746772315345485904553010148074111707560888632263011912602487943182895911506805988110386874574701526493567088069952842701471744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P08LogY) * q11EdgeS000G007082P08LogP6) / ((1 : Rat) - (q11EdgeS000G007082P08LogY ^ 2))))) + ((q11EdgeS000G007082P08LogUp - q11EdgeS000G007082P08LogDown) / q11EdgeS000G007082P08LogDown)) + ((q11EdgeS000G007082P08LogK : Rat) * L2.hi))) = N3.frac (319525682795) 1099511627776 := root129_rup_cert (319525682795 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G007082P08LogPositive.lo = N3.frac (159762839685) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G007082P08LogPositive.hi = N3.frac (319525682795) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319525679370 : Int) * 549755813888 = (159762839685 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P08LogY) * q11EdgeS000G007082P08LogP6) / ((1 : Rat) - (q11EdgeS000G007082P08LogY ^ 2))))) + ((q11EdgeS000G007082P08LogK : Rat) * L2.lo))) = q11EdgeS000G007082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319525682795 : Int) * 1099511627776 = (319525682795 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G007082P08LogY * q11EdgeS000G007082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P08LogY) * q11EdgeS000G007082P08LogP6) / ((1 : Rat) - (q11EdgeS000G007082P08LogY ^ 2))))) + ((q11EdgeS000G007082P08LogUp - q11EdgeS000G007082P08LogDown) / q11EdgeS000G007082P08LogDown)) + ((q11EdgeS000G007082P08LogK : Rat) * L2.hi))) = q11EdgeS000G007082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G007082P08LogValue : QI := ⟨((159762839685 : Rat) / 549755813888), ((319525682795 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082P08LogValue_exact : logI q11EdgeS000G007082P08LogArgument = q11EdgeS000G007082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G007082P08LogArgument q11EdgeS000G007082P08LogK q11EdgeS000G007082P08LogPositive q11EdgeS000G007082P08LogValue q11EdgeS000G007082P08LogK_exact q11EdgeS000G007082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P08LogArgument = N3.frac (33433183341223783520103606809559880284070561) (25001654585010863733774739594080414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001654585010863733774739594080414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001654585010863733774739594080414024999999 rfl
  have hInt7 : (0 : Int) * 25001654585010863733774739594080414025000000 < (33433183341223783520103606809559880284070561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33433183341223783520103606809559880284070560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G007082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P08LogPositive.lo = N3.frac (159762839685) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G007082P08LogPositive.hi = N3.frac (319525682795) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G007082P08LogValue.lo = N3.frac (159762839685) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G007082P08LogValue.hi = N3.frac (319525682795) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (159762839685 : Int) * 549755813888 = (159762839685 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G007082P08LogPositive.lo = q11EdgeS000G007082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319525682795 : Int) * 1099511627776 = (319525682795 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G007082P08LogPositive.hi = q11EdgeS000G007082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G007082P08AtanMagnitude : Rat := ((5781768328839911727919 : Rat) / 65866021950000000000)
def q11EdgeS000G007082P08AtanReduced : Rat := ((65866021950000000000 : Rat) / 5781768328839911727919)
def q11EdgeS000G007082P08AtanRatio : Rat := ((65866021950000000000 : Rat) / 5781768328839911727919)
def q11EdgeS000G007082P08AtanDown : Rat := ((12525658741 : Rat) / 1099511627776)
def q11EdgeS000G007082P08AtanUp : Rat := ((6262829371 : Rat) / 549755813888)
def q11EdgeS000G007082P08AtanIndex : Nat := 0
theorem q11EdgeS000G007082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G007082P08AtanArgument = q11EdgeS000G007082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G007082P08AtanArgument = N3.frac (5781768328839911727919) (65866021950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt5 : (0 : Int) * 65866021950000000000 ≤ (5781768328839911727919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781768328839911727919 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G007082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G007082P08AtanMagnitude = N3.frac (5781768328839911727919) (65866021950000000000) := rfl
  have hInt8 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5781768328839911727919 : Int) * 65866021950000000000 = (5781768328839911727919 : Int) * 65866021950000000000 := rfl
  have hBridge11 : q11EdgeS000G007082P08AtanArgument = q11EdgeS000G007082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G007082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G007082P08AtanMagnitude = q11EdgeS000G007082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G007082P08AtanMagnitude = N3.frac (5781768328839911727919) (65866021950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt5 : (1 : Int) * 65866021950000000000 < (5781768328839911727919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5715902306889911727918 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G007082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5781768328839911727919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5781768328839911727919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 65866021950000000000 * (5781768328839911727919 : Int) = (65866021950000000000 : Int) * 1 * (5781768328839911727919 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G007082P08AtanMagnitude) = N3.frac (65866021950000000000) (5781768328839911727919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G007082P08AtanReduced = N3.frac (65866021950000000000) (5781768328839911727919) := rfl
  have hInt14 : (5781768328839911727919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5781768328839911727919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (65866021950000000000 : Int) * 5781768328839911727919 = (65866021950000000000 : Int) * 5781768328839911727919 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G007082P08AtanMagnitude) = q11EdgeS000G007082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G007082P08AtanIndex_exact : atIdx q11EdgeS000G007082P08AtanReduced = q11EdgeS000G007082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G007082P08AtanReduced = N3.frac (65866021950000000000) (5781768328839911727919) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5781768328839911727919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5781768328839911727918 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (65866021950000000000 : Int) * 8 < (1 : Int) * 5781768328839911727919 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5254840153239911727918 rfl
  have hBridge13 : q11EdgeS000G007082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G007082P08AtanIndex]
theorem q11EdgeS000G007082P08AtanRatio_exact : (q11EdgeS000G007082P08AtanReduced - (q11EdgeS000G007082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G007082P08AtanReduced * ((q11EdgeS000G007082P08AtanIndex : Rat) / 4)) = q11EdgeS000G007082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G007082P08AtanReduced = N3.frac (65866021950000000000) (5781768328839911727919) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G007082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G007082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G007082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G007082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5781768328839911727919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5781768328839911727919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((65866021950000000000 : Int) * 1 - (0 : Int) * 5781768328839911727919) * (5781768328839911727919 : Int) = (65866021950000000000 : Int) * 5781768328839911727919 * 1 := rfl
  have hBridge16 : (q11EdgeS000G007082P08AtanReduced - ((q11EdgeS000G007082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (65866021950000000000) (5781768328839911727919) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5781768328839911727919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65866021950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5781768328839911727919 * 1 := rfl
  have hBridge22 : (q11EdgeS000G007082P08AtanReduced * ((q11EdgeS000G007082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G007082P08AtanReduced * ((q11EdgeS000G007082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5781768328839911727919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5781768328839911727919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (65866021950000000000 : Int) * 1 * (5781768328839911727919 : Int) = (65866021950000000000 : Int) * 5781768328839911727919 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P08AtanReduced - ((q11EdgeS000G007082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P08AtanReduced * ((q11EdgeS000G007082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (65866021950000000000) (5781768328839911727919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G007082P08AtanRatio = N3.frac (65866021950000000000) (5781768328839911727919) := rfl
  have hInt35 : (5781768328839911727919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5781768328839911727919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (65866021950000000000 : Int) * 5781768328839911727919 = (65866021950000000000 : Int) * 5781768328839911727919 := rfl
  have hBridge38 : ((q11EdgeS000G007082P08AtanReduced - ((q11EdgeS000G007082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P08AtanReduced * ((q11EdgeS000G007082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G007082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G007082P08AtanDown_exact : rdn q11EdgeS000G007082P08AtanRatio = q11EdgeS000G007082P08AtanDown := by
  have hBridge1 : q11EdgeS000G007082P08AtanRatio = N3.frac (65866021950000000000) (5781768328839911727919) := rfl
  have hInt2 : 0 < (5781768328839911727919 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12525658741 : Int) * 5781768328839911727919 ≤ (65866021950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2803642958722963910021 rfl
  have hInt4 : (65866021950000000000 : Int) * 1099511627776 < ((12525658741 : Int)+1) * 5781768328839911727919 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2978125370116947817897 rfl
  have hBridge5 : (rdn q11EdgeS000G007082P08AtanRatio) = N3.frac (12525658741) 1099511627776 := root129_rdn_cert (12525658741 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P08AtanDown = N3.frac (12525658741) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12525658741 : Int) * 1099511627776 = (12525658741 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G007082P08AtanRatio) = q11EdgeS000G007082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G007082P08AtanUp_exact : rup q11EdgeS000G007082P08AtanRatio = q11EdgeS000G007082P08AtanUp := by
  have hBridge1 : q11EdgeS000G007082P08AtanRatio = N3.frac (65866021950000000000) (5781768328839911727919) := rfl
  have hInt2 : 0 < (5781768328839911727919 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12525658742 : Int)-1) * 5781768328839911727919 < (65866021950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2803642958722963910020 rfl
  have hInt4 : (65866021950000000000 : Int) * 1099511627776 ≤ (12525658742 : Int) * 5781768328839911727919 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2978125370116947817898 rfl
  have hBridge5 : (rup q11EdgeS000G007082P08AtanRatio) = N3.frac (12525658742) 1099511627776 := root129_rup_cert (12525658742 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P08AtanUp = N3.frac (6262829371) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12525658742 : Int) * 549755813888 = (6262829371 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G007082P08AtanRatio) = q11EdgeS000G007082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G007082P08AtanH0 : Rat := ((8947108794628540699494655810543038148033747360464492598916375212423094163497218042332015962359191124974878401532729861940733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G007082P08AtanH1 : Rat := ((2466872941649543990775206943433114450051062620034238936530932619175607298786057566182741308813024347 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G007082P08AtanH2 : Rat := ((1224311524787317044971839901925218779846087043426988562118376404231275236493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G007082P08AtanH3 : Rat := ((144674058983894567374288279924664186142042491818255 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G007082P08AtanH4 : Rat := ((13296771986618857014422207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G007082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P08AtanP1 : Rat := ((156892126895989705081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G007082P08AtanP2 : Rat := ((24615139481947336211339736023137357216561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G007082P08AtanP3 : Rat := ((3861921587164167763191549388520647130994930183506237439046441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G007082P08AtanP4 : Rat := ((605905091715722575316956838071808107209655601491279995298730434758747385452666721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G007082P08AtanP5 : Rat := ((95061738536389426901119008724377682046524413724979841139439449791108723133819335503853531033773309401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G007082P08AtanP6 : Rat := ((14914438345404604626144848253480390939069471532339464558020034231193887085602709943784130191728790123949705066811354766481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G007082P08AtanH6_exact : hsum (-q11EdgeS000G007082P08AtanDown ^ 2) 6 0 = q11EdgeS000G007082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G007082P08AtanDown = N3.frac (12525658741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12525658741 : Int) * (12525658741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (156892126895989705081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P08AtanDown ^ 2) = (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) := pow_two q11EdgeS000G007082P08AtanDown
  have hBridge8 : (q11EdgeS000G007082P08AtanDown ^ 2) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P08AtanDown ^ 2)) = N3.frac (-156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G007082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G007082P08AtanH5_exact : hsum (-q11EdgeS000G007082P08AtanDown ^ 2) 5 1 = q11EdgeS000G007082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G007082P08AtanDown = N3.frac (12525658741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12525658741 : Int) * (12525658741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (156892126895989705081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P08AtanDown ^ 2) = (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) := pow_two q11EdgeS000G007082P08AtanDown
  have hBridge8 : (q11EdgeS000G007082P08AtanDown ^ 2) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P08AtanDown ^ 2)) = N3.frac (-156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-156892126895989705081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH6)) = q11EdgeS000G007082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P08AtanDown ^ 2) 5 0 q11EdgeS000G007082P08AtanH6 q11EdgeS000G007082P08AtanH5 q11EdgeS000G007082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e7d25ca506ebb1c3 : q11EdgeS000G007082P08AtanH4 = N3.frac (13296771986618857014422207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P08AtanH4_exact : hsum (-q11EdgeS000G007082P08AtanDown ^ 2) 4 2 = q11EdgeS000G007082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G007082P08AtanDown = N3.frac (12525658741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12525658741 : Int) * (12525658741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (156892126895989705081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P08AtanDown ^ 2) = (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) := pow_two q11EdgeS000G007082P08AtanDown
  have hBridge8 : (q11EdgeS000G007082P08AtanDown ^ 2) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P08AtanDown ^ 2)) = N3.frac (-156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P08AtanH4 = N3.frac (13296771986618857014422207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e7d25ca506ebb1c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-156892126895989705081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-156892126895989705081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH5) = N3.frac (-156892126895989705081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-156892126895989705081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296771986618857014422207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH5)) = N3.frac (13296771986618857014422207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296771986618857014422207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296771986618857014422207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH5)) = q11EdgeS000G007082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P08AtanDown ^ 2) 4 1 q11EdgeS000G007082P08AtanH5 q11EdgeS000G007082P08AtanH4 q11EdgeS000G007082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_334d34507a514725 : q11EdgeS000G007082P08AtanH3 = N3.frac (144674058983894567374288279924664186142042491818255) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P08AtanH3_exact : hsum (-q11EdgeS000G007082P08AtanDown ^ 2) 3 3 = q11EdgeS000G007082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G007082P08AtanDown = N3.frac (12525658741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12525658741 : Int) * (12525658741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (156892126895989705081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P08AtanDown ^ 2) = (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) := pow_two q11EdgeS000G007082P08AtanDown
  have hBridge8 : (q11EdgeS000G007082P08AtanDown ^ 2) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P08AtanDown ^ 2)) = N3.frac (-156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P08AtanH3 = N3.frac (144674058983894567374288279924664186142042491818255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_334d34507a514725
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P08AtanH4 = N3.frac (13296771986618857014422207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e7d25ca506ebb1c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-156892126895989705081 : Int) * (13296771986618857014422207 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2086158837831646839502644892547543413547133767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH4) = N3.frac (-2086158837831646839502644892547543413547133767) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2086158837831646839502644892547543413547133767 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144674058983894567374288279924664186142042491818255 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH4)) = N3.frac (144674058983894567374288279924664186142042491818255) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144674058983894567374288279924664186142042491818255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144674058983894567374288279924664186142042491818255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH4)) = q11EdgeS000G007082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P08AtanDown ^ 2) 3 2 q11EdgeS000G007082P08AtanH4 q11EdgeS000G007082P08AtanH3 q11EdgeS000G007082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_91397a6e14e3917b : q11EdgeS000G007082P08AtanH2 = N3.frac (1224311524787317044971839901925218779846087043426988562118376404231275236493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P08AtanH2_exact : hsum (-q11EdgeS000G007082P08AtanDown ^ 2) 2 4 = q11EdgeS000G007082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G007082P08AtanDown = N3.frac (12525658741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12525658741 : Int) * (12525658741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (156892126895989705081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P08AtanDown ^ 2) = (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) := pow_two q11EdgeS000G007082P08AtanDown
  have hBridge8 : (q11EdgeS000G007082P08AtanDown ^ 2) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P08AtanDown ^ 2)) = N3.frac (-156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P08AtanH2 = N3.frac (1224311524787317044971839901925218779846087043426988562118376404231275236493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_91397a6e14e3917b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P08AtanH3 = N3.frac (144674058983894567374288279924664186142042491818255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_334d34507a514725
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-156892126895989705081 : Int) * (144674058983894567374288279924664186142042491818255 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-22698220820659085877053217924750324471859421563075171979338652902053655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH3) = N3.frac (-22698220820659085877053217924750324471859421563075171979338652902053655) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-22698220820659085877053217924750324471859421563075171979338652902053655 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224311524787317044971839901925218779846087043426988562118376404231275236493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH3)) = N3.frac (1224311524787317044971839901925218779846087043426988562118376404231275236493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224311524787317044971839901925218779846087043426988562118376404231275236493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224311524787317044971839901925218779846087043426988562118376404231275236493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH3)) = q11EdgeS000G007082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P08AtanDown ^ 2) 2 3 q11EdgeS000G007082P08AtanH3 q11EdgeS000G007082P08AtanH2 q11EdgeS000G007082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ef0b529514da1b07 : q11EdgeS000G007082P08AtanH1 = N3.frac (2466872941649543990775206943433114450051062620034238936530932619175607298786057566182741308813024347) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P08AtanH1_exact : hsum (-q11EdgeS000G007082P08AtanDown ^ 2) 1 5 = q11EdgeS000G007082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G007082P08AtanDown = N3.frac (12525658741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12525658741 : Int) * (12525658741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (156892126895989705081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P08AtanDown ^ 2) = (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) := pow_two q11EdgeS000G007082P08AtanDown
  have hBridge8 : (q11EdgeS000G007082P08AtanDown ^ 2) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P08AtanDown ^ 2)) = N3.frac (-156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P08AtanH1 = N3.frac (2466872941649543990775206943433114450051062620034238936530932619175607298786057566182741308813024347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef0b529514da1b07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P08AtanH2 = N3.frac (1224311524787317044971839901925218779846087043426988562118376404231275236493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_91397a6e14e3917b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-156892126895989705081 : Int) * (1224311524787317044971839901925218779846087043426988562118376404231275236493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-192084839107154391043127192718242315061103287695012757900437859056484490582269093779901598720933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH2) = N3.frac (-192084839107154391043127192718242315061103287695012757900437859056484490582269093779901598720933) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-192084839107154391043127192718242315061103287695012757900437859056484490582269093779901598720933 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466872941649543990775206943433114450051062620034238936530932619175607298786057566182741308813024347 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH2)) = N3.frac (2466872941649543990775206943433114450051062620034238936530932619175607298786057566182741308813024347) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466872941649543990775206943433114450051062620034238936530932619175607298786057566182741308813024347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466872941649543990775206943433114450051062620034238936530932619175607298786057566182741308813024347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH2)) = q11EdgeS000G007082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P08AtanDown ^ 2) 1 4 q11EdgeS000G007082P08AtanH2 q11EdgeS000G007082P08AtanH1 q11EdgeS000G007082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6a292de03a7f3e6a : q11EdgeS000G007082P08AtanH0 = N3.frac (8947108794628540699494655810543038148033747360464492598916375212423094163497218042332015962359191124974878401532729861940733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P08AtanH0_exact : hsum (-q11EdgeS000G007082P08AtanDown ^ 2) 0 6 = q11EdgeS000G007082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G007082P08AtanDown = N3.frac (12525658741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12525658741 : Int) * (12525658741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (156892126895989705081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P08AtanDown ^ 2) = (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) := pow_two q11EdgeS000G007082P08AtanDown
  have hBridge8 : (q11EdgeS000G007082P08AtanDown ^ 2) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P08AtanDown ^ 2)) = N3.frac (-156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P08AtanH0 = N3.frac (8947108794628540699494655810543038148033747360464492598916375212423094163497218042332015962359191124974878401532729861940733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6a292de03a7f3e6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P08AtanH1 = N3.frac (2466872941649543990775206943433114450051062620034238936530932619175607298786057566182741308813024347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef0b529514da1b07
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-156892126895989705081 : Int) * (2466872941649543990775206943433114450051062620034238936530932619175607298786057566182741308813024347 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-387032942597563663104120447397996518683211688766873041859457990249846791136697059705186756486460950526089352840202607107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH1) = N3.frac (-387032942597563663104120447397996518683211688766873041859457990249846791136697059705186756486460950526089352840202607107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-387032942597563663104120447397996518683211688766873041859457990249846791136697059705186756486460950526089352840202607107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947108794628540699494655810543038148033747360464492598916375212423094163497218042332015962359191124974878401532729861940733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH1)) = N3.frac (8947108794628540699494655810543038148033747360464492598916375212423094163497218042332015962359191124974878401532729861940733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947108794628540699494655810543038148033747360464492598916375212423094163497218042332015962359191124974878401532729861940733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947108794628540699494655810543038148033747360464492598916375212423094163497218042332015962359191124974878401532729861940733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P08AtanDown ^ 2)) * q11EdgeS000G007082P08AtanH1)) = q11EdgeS000G007082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P08AtanDown ^ 2) 0 5 q11EdgeS000G007082P08AtanH1 q11EdgeS000G007082P08AtanH0 q11EdgeS000G007082P08AtanH1_exact hBridge33
theorem q11EdgeS000G007082P08AtanP0_exact : (q11EdgeS000G007082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G007082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e38688991190864c : q11EdgeS000G007082P08AtanP1 = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P08AtanP1_exact : (q11EdgeS000G007082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G007082P08AtanP1 = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e38688991190864c
  have hBridge2 : q11EdgeS000G007082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P08AtanDown = N3.frac (12525658741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12525658741 : Int) * (12525658741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (156892126895989705081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P08AtanDown ^ 2) = (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) := pow_two q11EdgeS000G007082P08AtanDown
  have hBridge10 : (q11EdgeS000G007082P08AtanDown ^ 2) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (156892126895989705081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (156892126895989705081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P08AtanP0 * (q11EdgeS000G007082P08AtanDown ^ 2)) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156892126895989705081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (156892126895989705081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P08AtanP0 * (q11EdgeS000G007082P08AtanDown ^ 2)) = q11EdgeS000G007082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P08AtanDown ^ 2) 0 q11EdgeS000G007082P08AtanP0 q11EdgeS000G007082P08AtanP1 q11EdgeS000G007082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_129409b15f3635e1 : q11EdgeS000G007082P08AtanP2 = N3.frac (24615139481947336211339736023137357216561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P08AtanP2_exact : (q11EdgeS000G007082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G007082P08AtanP2 = N3.frac (24615139481947336211339736023137357216561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_129409b15f3635e1
  have hBridge2 : q11EdgeS000G007082P08AtanP1 = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e38688991190864c
  have hBridge3 : q11EdgeS000G007082P08AtanDown = N3.frac (12525658741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12525658741 : Int) * (12525658741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (156892126895989705081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P08AtanDown ^ 2) = (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) := pow_two q11EdgeS000G007082P08AtanDown
  have hBridge10 : (q11EdgeS000G007082P08AtanDown ^ 2) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156892126895989705081 : Int) * (156892126895989705081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (24615139481947336211339736023137357216561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P08AtanP1 * (q11EdgeS000G007082P08AtanDown ^ 2)) = N3.frac (24615139481947336211339736023137357216561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24615139481947336211339736023137357216561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (24615139481947336211339736023137357216561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P08AtanP1 * (q11EdgeS000G007082P08AtanDown ^ 2)) = q11EdgeS000G007082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P08AtanDown ^ 2) 1 q11EdgeS000G007082P08AtanP1 q11EdgeS000G007082P08AtanP2 q11EdgeS000G007082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9cd7ee618c96997c : q11EdgeS000G007082P08AtanP3 = N3.frac (3861921587164167763191549388520647130994930183506237439046441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P08AtanP3_exact : (q11EdgeS000G007082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G007082P08AtanP3 = N3.frac (3861921587164167763191549388520647130994930183506237439046441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9cd7ee618c96997c
  have hBridge2 : q11EdgeS000G007082P08AtanP2 = N3.frac (24615139481947336211339736023137357216561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_129409b15f3635e1
  have hBridge3 : q11EdgeS000G007082P08AtanDown = N3.frac (12525658741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12525658741 : Int) * (12525658741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (156892126895989705081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P08AtanDown ^ 2) = (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) := pow_two q11EdgeS000G007082P08AtanDown
  have hBridge10 : (q11EdgeS000G007082P08AtanDown ^ 2) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24615139481947336211339736023137357216561 : Int) * (156892126895989705081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3861921587164167763191549388520647130994930183506237439046441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P08AtanP2 * (q11EdgeS000G007082P08AtanDown ^ 2)) = N3.frac (3861921587164167763191549388520647130994930183506237439046441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3861921587164167763191549388520647130994930183506237439046441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3861921587164167763191549388520647130994930183506237439046441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P08AtanP2 * (q11EdgeS000G007082P08AtanDown ^ 2)) = q11EdgeS000G007082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P08AtanDown ^ 2) 2 q11EdgeS000G007082P08AtanP2 q11EdgeS000G007082P08AtanP3 q11EdgeS000G007082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c5bea8bc2975ac30 : q11EdgeS000G007082P08AtanP4 = N3.frac (605905091715722575316956838071808107209655601491279995298730434758747385452666721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P08AtanP4_exact : (q11EdgeS000G007082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G007082P08AtanP4 = N3.frac (605905091715722575316956838071808107209655601491279995298730434758747385452666721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5bea8bc2975ac30
  have hBridge2 : q11EdgeS000G007082P08AtanP3 = N3.frac (3861921587164167763191549388520647130994930183506237439046441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9cd7ee618c96997c
  have hBridge3 : q11EdgeS000G007082P08AtanDown = N3.frac (12525658741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12525658741 : Int) * (12525658741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (156892126895989705081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P08AtanDown ^ 2) = (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) := pow_two q11EdgeS000G007082P08AtanDown
  have hBridge10 : (q11EdgeS000G007082P08AtanDown ^ 2) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3861921587164167763191549388520647130994930183506237439046441 : Int) * (156892126895989705081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (605905091715722575316956838071808107209655601491279995298730434758747385452666721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P08AtanP3 * (q11EdgeS000G007082P08AtanDown ^ 2)) = N3.frac (605905091715722575316956838071808107209655601491279995298730434758747385452666721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (605905091715722575316956838071808107209655601491279995298730434758747385452666721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (605905091715722575316956838071808107209655601491279995298730434758747385452666721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P08AtanP3 * (q11EdgeS000G007082P08AtanDown ^ 2)) = q11EdgeS000G007082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P08AtanDown ^ 2) 3 q11EdgeS000G007082P08AtanP3 q11EdgeS000G007082P08AtanP4 q11EdgeS000G007082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6d93ac542e35c2bd : q11EdgeS000G007082P08AtanP5 = N3.frac (95061738536389426901119008724377682046524413724979841139439449791108723133819335503853531033773309401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P08AtanP5_exact : (q11EdgeS000G007082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G007082P08AtanP5 = N3.frac (95061738536389426901119008724377682046524413724979841139439449791108723133819335503853531033773309401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d93ac542e35c2bd
  have hBridge2 : q11EdgeS000G007082P08AtanP4 = N3.frac (605905091715722575316956838071808107209655601491279995298730434758747385452666721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5bea8bc2975ac30
  have hBridge3 : q11EdgeS000G007082P08AtanDown = N3.frac (12525658741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12525658741 : Int) * (12525658741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (156892126895989705081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P08AtanDown ^ 2) = (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) := pow_two q11EdgeS000G007082P08AtanDown
  have hBridge10 : (q11EdgeS000G007082P08AtanDown ^ 2) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (605905091715722575316956838071808107209655601491279995298730434758747385452666721 : Int) * (156892126895989705081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (95061738536389426901119008724377682046524413724979841139439449791108723133819335503853531033773309401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P08AtanP4 * (q11EdgeS000G007082P08AtanDown ^ 2)) = N3.frac (95061738536389426901119008724377682046524413724979841139439449791108723133819335503853531033773309401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95061738536389426901119008724377682046524413724979841139439449791108723133819335503853531033773309401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (95061738536389426901119008724377682046524413724979841139439449791108723133819335503853531033773309401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P08AtanP4 * (q11EdgeS000G007082P08AtanDown ^ 2)) = q11EdgeS000G007082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P08AtanDown ^ 2) 4 q11EdgeS000G007082P08AtanP4 q11EdgeS000G007082P08AtanP5 q11EdgeS000G007082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_db20f48e40439b07 : q11EdgeS000G007082P08AtanP6 = N3.frac (14914438345404604626144848253480390939069471532339464558020034231193887085602709943784130191728790123949705066811354766481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G007082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P08AtanP6_exact : (q11EdgeS000G007082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G007082P08AtanP6 = N3.frac (14914438345404604626144848253480390939069471532339464558020034231193887085602709943784130191728790123949705066811354766481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_db20f48e40439b07
  have hBridge2 : q11EdgeS000G007082P08AtanP5 = N3.frac (95061738536389426901119008724377682046524413724979841139439449791108723133819335503853531033773309401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d93ac542e35c2bd
  have hBridge3 : q11EdgeS000G007082P08AtanDown = N3.frac (12525658741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12525658741 : Int) * (12525658741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (156892126895989705081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P08AtanDown ^ 2) = (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanDown) := pow_two q11EdgeS000G007082P08AtanDown
  have hBridge10 : (q11EdgeS000G007082P08AtanDown ^ 2) = N3.frac (156892126895989705081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95061738536389426901119008724377682046524413724979841139439449791108723133819335503853531033773309401 : Int) * (156892126895989705081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14914438345404604626144848253480390939069471532339464558020034231193887085602709943784130191728790123949705066811354766481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P08AtanP5 * (q11EdgeS000G007082P08AtanDown ^ 2)) = N3.frac (14914438345404604626144848253480390939069471532339464558020034231193887085602709943784130191728790123949705066811354766481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14914438345404604626144848253480390939069471532339464558020034231193887085602709943784130191728790123949705066811354766481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14914438345404604626144848253480390939069471532339464558020034231193887085602709943784130191728790123949705066811354766481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P08AtanP5 * (q11EdgeS000G007082P08AtanDown ^ 2)) = q11EdgeS000G007082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P08AtanDown ^ 2) 5 q11EdgeS000G007082P08AtanP5 q11EdgeS000G007082P08AtanP6 q11EdgeS000G007082P08AtanP5_exact hBridge19
def q11EdgeS000G007082P08AtanSeries : QI := ⟨((1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299 : Rat) / (45045 * 2 ^ 520)), ((1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G007082P08AtanShifted : QI := ⟨((1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299 : Rat) / (45045 * 2 ^ 520)), ((1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G007082P08AtanPositive : QI := ⟨((4598681008482760987007934877330328546954859865188218848649912969623094172866369149776838603606350303362292320551509219741545856288656755599458563031231642159371174467669436807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4598681008485443084714196458582985025442412143356370145441180898775262819247369942085768776185811770011158558833917619327940073776225016240941646840908147291031511777715312249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G007082P08AtanValue : QI := ⟨((857291854623 : Rat) / 549755813888), ((26790370457 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_45cc6a42b5490c75 : q11EdgeS000G007082P08AtanSeries.lo = N3.frac (1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0f116901f04e060 : q11EdgeS000G007082P08AtanSeries.hi = N3.frac (1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P08AtanSeries_exact : atser q11EdgeS000G007082P08AtanRatio = q11EdgeS000G007082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G007082P08AtanRatio q11EdgeS000G007082P08AtanDown q11EdgeS000G007082P08AtanUp q11EdgeS000G007082P08AtanH0 q11EdgeS000G007082P08AtanP6 q11EdgeS000G007082P08AtanSeries
    q11EdgeS000G007082P08AtanDown_exact q11EdgeS000G007082P08AtanUp_exact q11EdgeS000G007082P08AtanH0_exact q11EdgeS000G007082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P08AtanDown = N3.frac (12525658741) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G007082P08AtanUp = N3.frac (6262829371) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G007082P08AtanH0 = N3.frac (8947108794628540699494655810543038148033747360464492598916375212423094163497218042332015962359191124974878401532729861940733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6a292de03a7f3e6a
  have hBridge7 : q11EdgeS000G007082P08AtanP6 = N3.frac (14914438345404604626144848253480390939069471532339464558020034231193887085602709943784130191728790123949705066811354766481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_db20f48e40439b07
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (12525658741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12525658741 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G007082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (12525658741 : Int) * (8947108794628540699494655810543038148033747360464492598916375212423094163497218042332015962359191124974878401532729861940733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (112068431480116954660699489836114845735615359588587749541746702307523061199275012301118923763075929296231209055570545592809665525397153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanH0) = N3.frac (112068431480116954660699489836114845735615359588587749541746702307523061199275012301118923763075929296231209055570545592809665525397153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12525658741 : Int) * (14914438345404604626144848253480390939069471532339464558020034231193887085602709943784130191728790123949705066811354766481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (186813165028222763117120255658325242438052724505298478420423343421072926639546599060647308953109725917405096714477634828824751460421 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanP6) = N3.frac (186813165028222763117120255658325242438052724505298478420423343421072926639546599060647308953109725917405096714477634828824751460421) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (186813165028222763117120255658325242438052724505298478420423343421072926639546599060647308953109725917405096714477634828824751460421 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (186813165028222763117120255658325242438052724505298478420423343421072926639546599060647308953109725917405096714477634828824751460421 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanP6) / (13 : Rat)) = N3.frac (186813165028222763117120255658325242438052724505298478420423343421072926639546599060647308953109725917405096714477634828824751460421) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((112068431480116954660699489836114845735615359588587749541746702307523061199275012301118923763075929296231209055570545592809665525397153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (186813165028222763117120255658325242438052724505298478420423343421072926639546599060647308953109725917405096714477634828824751460421 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanH0) - ((q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanP6) / (13 : Rat))) = N3.frac (1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((112068431480116954660699489836114845735615359588587749541746702307523061199275012301118923763075929296231209055570545592809665525397153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (186813165028222763117120255658325242438052724505298478420423343421072926639546599060647308953109725917405096714477634828824751460421 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1761271464940341889342755552686967153929379346792304248204491682464931555041157451062163779038632821391489783403387079145081946783987654698625797799022075278829 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanH0) + ((q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanP6) / (13 : Rat))) = N3.frac (1761271464940341889342755552686967153929379346792304248204491682464931555041157451062163779038632821391489783403387079145081946783987654698625797799022075278829) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6262829371 : Int) * 1099511627776 - (12525658741 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G007082P08AtanUp - q11EdgeS000G007082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1761271464940341889342755552686967153929379346792304248204491682464931555041157451062163779038632821391489783403387079145081946783987654698625797799022075278829 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanH0) + ((q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P08AtanUp - q11EdgeS000G007082P08AtanDown)) = N3.frac (1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G007082P08AtanSeries.lo = N3.frac (1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45cc6a42b5490c75
  have hBridge52 : q11EdgeS000G007082P08AtanSeries.hi = N3.frac (1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0f116901f04e060
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanH0) - ((q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanP6) / (13 : Rat))) = q11EdgeS000G007082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanH0) + ((q11EdgeS000G007082P08AtanDown * q11EdgeS000G007082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P08AtanUp - q11EdgeS000G007082P08AtanDown)) = q11EdgeS000G007082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_26a7f15e48dfd3f0 : q11EdgeS000G007082P08AtanShifted.lo = N3.frac (1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e791198a81f3fb8 : q11EdgeS000G007082P08AtanShifted.hi = N3.frac (1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P08AtanShifted_exact : atanS q11EdgeS000G007082P08AtanReduced = q11EdgeS000G007082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G007082P08AtanReduced q11EdgeS000G007082P08AtanRatio q11EdgeS000G007082P08AtanIndex q11EdgeS000G007082P08AtanSeries q11EdgeS000G007082P08AtanShifted
    q11EdgeS000G007082P08AtanIndex_exact q11EdgeS000G007082P08AtanRatio_exact q11EdgeS000G007082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P08AtanSeries.lo = N3.frac (1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45cc6a42b5490c75
  have hBridge5 : q11EdgeS000G007082P08AtanSeries.hi = N3.frac (1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0f116901f04e060
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G007082P08AtanSeries.lo) = N3.frac (1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G007082P08AtanSeries.hi) = N3.frac (1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G007082P08AtanShifted.lo = N3.frac (1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26a7f15e48dfd3f0
  have hBridge17 : q11EdgeS000G007082P08AtanShifted.hi = N3.frac (1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e791198a81f3fb8
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G007082P08AtanSeries.lo) = q11EdgeS000G007082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G007082P08AtanSeries.hi) = q11EdgeS000G007082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G007082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b9614864e5c867d7 : q11EdgeS000G007082P08AtanPositive.lo = N3.frac (4598681008482760987007934877330328546954859865188218848649912969623094172866369149776838603606350303362292320551509219741545856288656755599458563031231642159371174467669436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ee472095153511e : q11EdgeS000G007082P08AtanPositive.hi = N3.frac (4598681008485443084714196458582985025442412143356370145441180898775262819247369942085768776185811770011158558833917619327940073776225016240941646840908147291031511777715312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P08AtanPositive_exact : atanP q11EdgeS000G007082P08AtanMagnitude = q11EdgeS000G007082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G007082P08AtanMagnitude q11EdgeS000G007082P08AtanReduced q11EdgeS000G007082P08AtanShifted q11EdgeS000G007082P08AtanPositive
    q11EdgeS000G007082P08AtanReduced_exact q11EdgeS000G007082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P08AtanMagnitude = N3.frac (5781768328839911727919) (65866021950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt7 : (1 : Int) * 65866021950000000000 < (5781768328839911727919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5715902306889911727918 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G007082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G007082P08AtanShifted.lo = N3.frac (1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26a7f15e48dfd3f0
  have hBridge24 : q11EdgeS000G007082P08AtanShifted.hi = N3.frac (1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e791198a81f3fb8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1761271465080961052791739422749551201145412523034749851540835307955382280287482321037300121396952009803984779244281483257445708112313108763099338610643916256749 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4598681008482760987007934877330328546954859865188218848649912969623094172866369149776838603606350303362292320551509219741545856288656755599458563031231642159371174467669436807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P08AtanShifted.hi) = N3.frac (4598681008482760987007934877330328546954859865188218848649912969623094172866369149776838603606350303362292320551509219741545856288656755599458563031231642159371174467669436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1761271464940341889342754258071733508345630945148932536010561586759550733322701997528393871003251209333558293117536034094681339166667423368616434043494454561299 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4598681008485443084714196458582985025442412143356370145441180898775262819247369942085768776185811770011158558833917619327940073776225016240941646840908147291031511777715312249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P08AtanShifted.lo) = N3.frac (4598681008485443084714196458582985025442412143356370145441180898775262819247369942085768776185811770011158558833917619327940073776225016240941646840908147291031511777715312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G007082P08AtanPositive.lo = N3.frac (4598681008482760987007934877330328546954859865188218848649912969623094172866369149776838603606350303362292320551509219741545856288656755599458563031231642159371174467669436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9614864e5c867d7
  have hBridge46 : q11EdgeS000G007082P08AtanPositive.hi = N3.frac (4598681008485443084714196458582985025442412143356370145441180898775262819247369942085768776185811770011158558833917619327940073776225016240941646840908147291031511777715312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ee472095153511e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4598681008482760987007934877330328546954859865188218848649912969623094172866369149776838603606350303362292320551509219741545856288656755599458563031231642159371174467669436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4598681008482760987007934877330328546954859865188218848649912969623094172866369149776838603606350303362292320551509219741545856288656755599458563031231642159371174467669436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P08AtanShifted.hi) = q11EdgeS000G007082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4598681008485443084714196458582985025442412143356370145441180898775262819247369942085768776185811770011158558833917619327940073776225016240941646840908147291031511777715312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4598681008485443084714196458582985025442412143356370145441180898775262819247369942085768776185811770011158558833917619327940073776225016240941646840908147291031511777715312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P08AtanShifted.lo) = q11EdgeS000G007082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G007082P08AtanValue_exact : atanI q11EdgeS000G007082P08AtanArgument = q11EdgeS000G007082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G007082P08AtanArgument q11EdgeS000G007082P08AtanMagnitude q11EdgeS000G007082P08AtanPositive q11EdgeS000G007082P08AtanValue
    q11EdgeS000G007082P08AtanMagnitude_exact q11EdgeS000G007082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P08AtanArgument = N3.frac (5781768328839911727919) (65866021950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt7 : (0 : Int) * 65866021950000000000 ≤ (5781768328839911727919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781768328839911727919 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G007082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P08AtanPositive.lo = N3.frac (4598681008482760987007934877330328546954859865188218848649912969623094172866369149776838603606350303362292320551509219741545856288656755599458563031231642159371174467669436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9614864e5c867d7
  have hBridge10 : q11EdgeS000G007082P08AtanPositive.hi = N3.frac (4598681008485443084714196458582985025442412143356370145441180898775262819247369942085768776185811770011158558833917619327940073776225016240941646840908147291031511777715312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ee472095153511e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1714583709246 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4598681008482760987007934877330328546954859865188218848649912969623094172866369149776838603606350303362292320551509219741545856288656755599458563031231642159371174467669436807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2362836288529576991829338223956034745378108802220984244177829706981582139884138375562794581400094948446594931528571330379055019253157812504707666477987805120112748749737951232 rfl
  have hInt13 : (4598681008482760987007934877330328546954859865188218848649912969623094172866369149776838603606350303362292320551509219741545856288656755599458563031231642159371174467669436807 : Int) * 1099511627776 < ((1714583709246 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 586161310124057218865544373915949330853864017059212824667667486536224797296832930931543444776312106730638882201947537593148807169030338097036004027281033279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G007082P08AtanPositive.lo) = N3.frac (1714583709246) 1099511627776 := root129_rdn_cert (1714583709246 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1714583709248 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4598681008485443084714196458582985025442412143356370145441180898775262819247369942085768776185811770011158558833917619327940073776225016240941646840908147291031511777715312249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2362836304741889891894465412084582591707315758553073660377924496308487834240682583032734455786941372050106932649403674596794494661069092248609533267393636025878453218101428223 rfl
  have hInt17 : (4598681008485443084714196458582985025442412143356370145441180898775262819247369942085768776185811770011158558833917619327940073776225016240941646840908147291031511777715312249 : Int) * 1099511627776 ≤ (1714583709248 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 586161293911744318800417185787401484524657060727123408467572697209319102940288723461603570389465683127126881081115193375409331761119058353134137237875202374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G007082P08AtanPositive.hi) = N3.frac (1714583709248) 1099511627776 := root129_rup_cert (1714583709248 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G007082P08AtanValue.lo = N3.frac (857291854623) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G007082P08AtanValue.hi = N3.frac (26790370457) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714583709246 : Int) * 549755813888 = (857291854623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G007082P08AtanPositive.lo) = q11EdgeS000G007082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714583709248 : Int) * 17179869184 = (26790370457 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G007082P08AtanPositive.hi) = q11EdgeS000G007082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G007082P08 : EV := ⟨⟨((-1064060183387 : Rat) / 1099511627776), ((-532030090703 : Rat) / 549755813888)⟩, ⟨((159762839685 : Rat) / 1099511627776), ((319525682795 : Rat) / 2199023255552)⟩, ⟨((857291854623 : Rat) / 549755813888), ((26790370457 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS000G007082P08AtU_exact : edge q11EdgeS000G007082P08U q11EdgeS000G007082Y = q11EdgeS000G007082P08 := by
  refine q11Edge082_exact q11EdgeS000G007082P08U q11EdgeS000G007082Y q11EdgeS000G007082P08LogArgument q11EdgeS000G007082P08AtanArgument q11EdgeS000G007082P08LogValue q11EdgeS000G007082P08AtanValue q11EdgeS000G007082P08
    q11EdgeS000G007082P08LogArgument_exact q11EdgeS000G007082P08AtanArgument_exact q11EdgeS000G007082P08LogValue_exact q11EdgeS000G007082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P08U = N3.frac (5781768328839911727919) (5000165455763525405000) := rfl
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
  have hInt18 : (0 : Int) * 5000165455763525405000 ≤ (5781768328839911727919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781768328839911727919 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G007082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000033091152705081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000033091152705080 rfl
  have hInt22 : (0 : Int) * 1000033091152705081 ≤ (13173204390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13173204390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G007082P08LogValue.lo = N3.frac (159762839685) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G007082P08LogValue.hi = N3.frac (319525682795) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (159762839685 : Int) * (1099511627776 : Int) = (159762839685 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P08LogValue.lo) = N3.frac (159762839685) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319525682795 : Int) * (2199023255552 : Int) = (319525682795 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P08LogValue.hi) = N3.frac (319525682795) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G007082P08AtanValue.lo = N3.frac (857291854623) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G007082P08AtanValue.hi = N3.frac (26790370457) (17179869184) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((159762839685 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-939748788091 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P08LogValue.lo) - (1 : Rat)) = N3.frac (-939748788091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5781768328839911727919 : Int) * (-939748788091 : Int) * (5497740059415878738979879649280000 : Int) = (-5433409780050233410263297979412629 : Int) * 5000165455763525405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P08LogValue.lo) - (1 : Rat))) = N3.frac (-5433409780050233410263297979412629) (5497740059415878738979879649280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295109421418655264828030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13173204390000000 : Int) * (857291854623 : Int) * (4295109421418655264828030976 : Int) = (88228756428366760898203125 : Int) * 1000033091152705081 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G007082Y * q11EdgeS000G007082P08AtanValue.lo) = N3.frac (88228756428366760898203125) (4295109421418655264828030976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295109421418655264828030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5433409780050233410263297979412629 : Int) * 4295109421418655264828030976 + (88228756428366760898203125 : Int) * 5497740059415878738979879649280000) * (5497740059415878738979879649280000 : Int) = (-5320476971821923956313597979412629 : Int) * 5497740059415878738979879649280000 * 4295109421418655264828030976 := rfl
  have hBridge57 : ((q11EdgeS000G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P08AtanValue.lo)) = N3.frac (-5320476971821923956313597979412629) (5497740059415878738979879649280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319525682795 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879497572757 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879497572757) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5781768328839911727919 : Int) * (-1879497572757 : Int) * (10995480118831757477959759298560000 : Int) = (-10866819540297910294249898290702683 : Int) * 5000165455763525405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10866819540297910294249898290702683) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134222169419332977025875968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13173204390000000 : Int) * (26790370457 : Int) * (134222169419332977025875968 : Int) = (2757148638389677392421875 : Int) * 1000033091152705081 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS000G007082Y * q11EdgeS000G007082P08AtanValue.hi) = N3.frac (2757148638389677392421875) (134222169419332977025875968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134222169419332977025875968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10866819540297910294249898290702683 : Int) * 134222169419332977025875968 + (2757148638389677392421875 : Int) * 10995480118831757477959759298560000) * (10995480118831757477959759298560000 : Int) = (-10640953923841027922262698290702683 : Int) * 10995480118831757477959759298560000 * 134222169419332977025875968 := rfl
  have hBridge77 : ((q11EdgeS000G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P08AtanValue.hi)) = N3.frac (-10640953923841027922262698290702683) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497740059415878738979879649280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1064060183387 : Int) * 5497740059415878738979879649280000 ≤ (-5320476971821923956313597979412629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3469313488231018248821794349776896 rfl
  have hInt80 : (-5320476971821923956313597979412629 : Int) * 1099511627776 < ((-1064060183387 : Int)+1) * 5497740059415878738979879649280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2028426571184860490158085299503103 rfl
  have hBridge81 : (rdn ((q11EdgeS000G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P08AtanValue.lo))) = N3.frac (-1064060183387) 1099511627776 := root129_rdn_cert (-1064060183387 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995480118831757477959759298560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1064060181406 : Int)-1) * 10995480118831757477959759298560000 < (-10640953923841027922262698290702683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9318833850363696775328841693396991 rfl
  have hInt84 : (-10640953923841027922262698290702683 : Int) * 1099511627776 ≤ (-1064060181406 : Int) * 10995480118831757477959759298560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1676646268468060702630917605163008 rfl
  have hBridge85 : (rup ((q11EdgeS000G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P08AtanValue.hi))) = N3.frac (-1064060181406) 1099511627776 := root129_rup_cert (-1064060181406 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G007082P08.g.lo = N3.frac (-1064060183387) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1064060183387 : Int) * 1099511627776 = (-1064060183387 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P08AtanValue.lo))) = q11EdgeS000G007082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G007082P08.g.hi = N3.frac (-532030090703) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1064060181406 : Int) * 549755813888 = (-532030090703 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P08AtanValue.hi))) = q11EdgeS000G007082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G007082P08.l.lo = N3.frac (159762839685) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (159762839685 : Int) * 1099511627776 = (159762839685 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P08LogValue.lo) = q11EdgeS000G007082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G007082P08.l.hi = N3.frac (319525682795) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319525682795 : Int) * 2199023255552 = (319525682795 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P08LogValue.hi) = q11EdgeS000G007082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G007082P08.a.lo = N3.frac (857291854623) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (857291854623 : Int) * 549755813888 = (857291854623 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G007082P08AtanValue.lo = q11EdgeS000G007082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G007082P08.a.hi = N3.frac (26790370457) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (26790370457 : Int) * 17179869184 = (26790370457 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS000G007082P08AtanValue.hi = q11EdgeS000G007082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G007082P08_exact : edge (q11EdgeS000G007082X - pinnedEdge 8) q11EdgeS000G007082Y = q11EdgeS000G007082P08 := by
  rw [q11EdgeS000G007082P08U_exact]
  exact q11EdgeS000G007082P08AtU_exact

end Li2Lean.P0.Q11Data
end
