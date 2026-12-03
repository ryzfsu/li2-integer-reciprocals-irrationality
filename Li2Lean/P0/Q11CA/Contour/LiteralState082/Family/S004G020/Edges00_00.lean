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
def q11EdgeS004G020082P00U : Rat := ((10478784304034566332039 : Rat) / 5757660409708729805000)
def q11EdgeS004G020082P00LogArgument : Rat := ((129671155263248940543237945863022630397897521 : Rat) / 33150653393527298359355878426495338025000000)
def q11EdgeS004G020082P00AtanArgument : Rat := ((3492928101344855444013 : Rat) / 1485718485850000000000)
theorem q11EdgeS004G020082P00U_exact : q11EdgeS004G020082X - pinnedEdge 0 = q11EdgeS004G020082P00U := by
  have hBridge1 : q11EdgeS004G020082X = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11918199406461748783289 : Int) * 32 - (8 : Int) * 5757660409708729805000) * (5757660409708729805000 : Int) = (10478784304034566332039 : Int) * 5757660409708729805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G020082X - pinnedEdge 0) = N3.frac (10478784304034566332039) (5757660409708729805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G020082P00U = N3.frac (10478784304034566332039) (5757660409708729805000) := rfl
  have hInt9 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10478784304034566332039 : Int) * 5757660409708729805000 = (10478784304034566332039 : Int) * 5757660409708729805000 := rfl
  have hBridge12 : (q11EdgeS004G020082X - pinnedEdge 0) = q11EdgeS004G020082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G020082P00LogArgument_exact : q11EdgeS004G020082P00U ^ 2 + q11EdgeS004G020082Y ^ 2 = q11EdgeS004G020082P00LogArgument := by
  have hBridge1 : q11EdgeS004G020082P00U = N3.frac (10478784304034566332039) (5757660409708729805000) := rfl
  have hInt2 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10478784304034566332039 : Int) * (10478784304034566332039 : Int) * (33150653393527298359355878426495338025000000 : Int) = (109804920490481190691235445863022630397897521 : Int) * 5757660409708729805000 * 5757660409708729805000 := rfl
  have hBridge6 : (q11EdgeS004G020082P00U * q11EdgeS004G020082P00U) = N3.frac (109804920490481190691235445863022630397897521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P00U ^ 2) = (q11EdgeS004G020082P00U * q11EdgeS004G020082P00U) := pow_two q11EdgeS004G020082P00U
  have hBridge8 : (q11EdgeS004G020082P00U ^ 2) = N3.frac (109804920490481190691235445863022630397897521) (33150653393527298359355878426495338025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((109804920490481190691235445863022630397897521 : Int) * 1326026135741091934374235137059813521 + (794649390910709994080100000000000000 : Int) * 33150653393527298359355878426495338025000000) * (33150653393527298359355878426495338025000000 : Int) = (129671155263248940543237945863022630397897521 : Int) * 33150653393527298359355878426495338025000000 * 1326026135741091934374235137059813521 := rfl
  have hBridge21 : ((q11EdgeS004G020082P00U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = N3.frac (129671155263248940543237945863022630397897521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G020082P00LogArgument = N3.frac (129671155263248940543237945863022630397897521) (33150653393527298359355878426495338025000000) := rfl
  have hInt23 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129671155263248940543237945863022630397897521 : Int) * 33150653393527298359355878426495338025000000 = (129671155263248940543237945863022630397897521 : Int) * 33150653393527298359355878426495338025000000 := rfl
  have hBridge26 : ((q11EdgeS004G020082P00U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = q11EdgeS004G020082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G020082P00AtanArgument_exact : q11EdgeS004G020082P00U / q11EdgeS004G020082Y = q11EdgeS004G020082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G020082P00U = N3.frac (10478784304034566332039) (5757660409708729805000) := rfl
  have hBridge2 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891431091510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10478784304034566332039 : Int) * 1151532081941745961 * (1485718485850000000000 : Int) = (3492928101344855444013 : Int) * 5757660409708729805000 * (891431091510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G020082P00U / q11EdgeS004G020082Y) = N3.frac (3492928101344855444013) (1485718485850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G020082P00AtanArgument = N3.frac (3492928101344855444013) (1485718485850000000000) := rfl
  have hInt10 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3492928101344855444013 : Int) * 1485718485850000000000 = (3492928101344855444013 : Int) * 1485718485850000000000 := rfl
  have hBridge13 : (q11EdgeS004G020082P00U / q11EdgeS004G020082Y) = q11EdgeS004G020082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G020082P00LogK : Int := 2
def q11EdgeS004G020082P00LogDown : Rat := ((1075204621961 : Rat) / 1099511627776)
def q11EdgeS004G020082P00LogUp : Rat := ((537602310981 : Rat) / 549755813888)
def q11EdgeS004G020082P00LogY : Rat := ((-24307005815 : Rat) / 2174716249737)
theorem q11EdgeS004G020082P00LogK_exact : logRed q11EdgeS004G020082P00LogArgument = q11EdgeS004G020082P00LogK := by
  have hBridge1 : q11EdgeS004G020082P00LogArgument = N3.frac (129671155263248940543237945863022630397897521) (33150653393527298359355878426495338025000000) := rfl
  have hInt2 : (33150653393527298359355878426495338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1247789469703068364558707009112755051795119 : Int) * 129671155263248940543237945863022630397897521 + (4880817887387574561170151251443717622383618 : Int) * 33150653393527298359355878426495338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G020082P00LogArgument.num = (129671155263248940543237945863022630397897521 : Int) ∧ q11EdgeS004G020082P00LogArgument.den = (33150653393527298359355878426495338025000000 : Nat) := N3.canonical hInt2 (-1247789469703068364558707009112755051795119) (4880817887387574561170151251443717622383618) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 129671155263248940543237945863022630397897521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (129671155263248940543237945863022630397897521 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 129671155263248940543237945863022630397897521 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33150653393527298359355878426495338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33150653393527298359355878426495338025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33150653393527298359355878426495338025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (132602613574109193437423513705981352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129671155263248940543237945863022630397897521 : Int) * 1 * (132602613574109193437423513705981352100000000 : Int) = (129671155263248940543237945863022630397897521 : Int) * 33150653393527298359355878426495338025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G020082P00LogArgument / pow2z (2 : Int)) = N3.frac (129671155263248940543237945863022630397897521) (132602613574109193437423513705981352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (132602613574109193437423513705981352100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132602613574109193437423513705981352099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (129671155263248940543237945863022630397897521 : Int) * 3 ≤ (4 : Int) * 132602613574109193437423513705981352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141396988506689952119980217234857517206307437 rfl
  have hBridge42 : (q11EdgeS004G020082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (132602613574109193437423513705981352100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132602613574109193437423513705981352099999999 rfl
  have hInt45 : (2 : Int) * 132602613574109193437423513705981352100000000 ≤ (129671155263248940543237945863022630397897521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123808238641528434754866810177105186993692563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G020082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G020082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G020082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 129671155263248940543237945863022630397897521 : Int) - (Nat.log2 33150653393527298359355878426495338025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G020082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G020082P00LogDown_exact : rdn (q11EdgeS004G020082P00LogArgument / pow2z q11EdgeS004G020082P00LogK) = q11EdgeS004G020082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G020082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P00LogArgument = N3.frac (129671155263248940543237945863022630397897521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (132602613574109193437423513705981352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129671155263248940543237945863022630397897521 : Int) * 1 * (132602613574109193437423513705981352100000000 : Int) = (129671155263248940543237945863022630397897521 : Int) * 33150653393527298359355878426495338025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P00LogArgument / pow2z q11EdgeS004G020082P00LogK) = N3.frac (129671155263248940543237945863022630397897521) (132602613574109193437423513705981352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (132602613574109193437423513705981352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1075204621961 : Int) * 132602613574109193437423513705981352100000000 ≤ (129671155263248940543237945863022630397897521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98630019783424401450595687121388414645143296 rfl
  have hInt18 : (129671155263248940543237945863022630397897521 : Int) * 1099511627776 < ((1075204621961 : Int)+1) * 132602613574109193437423513705981352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33972593790684791986827826584592937454856703 rfl
  have hBridge19 : (rdn (q11EdgeS004G020082P00LogArgument / pow2z q11EdgeS004G020082P00LogK)) = N3.frac (1075204621961) 1099511627776 := root129_rdn_cert (1075204621961 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P00LogDown = N3.frac (1075204621961) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1075204621961 : Int) * 1099511627776 = (1075204621961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G020082P00LogArgument / pow2z q11EdgeS004G020082P00LogK)) = q11EdgeS004G020082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P00LogUp_exact : rup (q11EdgeS004G020082P00LogArgument / pow2z q11EdgeS004G020082P00LogK) = q11EdgeS004G020082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G020082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P00LogArgument = N3.frac (129671155263248940543237945863022630397897521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (132602613574109193437423513705981352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129671155263248940543237945863022630397897521 : Int) * 1 * (132602613574109193437423513705981352100000000 : Int) = (129671155263248940543237945863022630397897521 : Int) * 33150653393527298359355878426495338025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P00LogArgument / pow2z q11EdgeS004G020082P00LogK) = N3.frac (129671155263248940543237945863022630397897521) (132602613574109193437423513705981352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (132602613574109193437423513705981352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1075204621962 : Int)-1) * 132602613574109193437423513705981352100000000 < (129671155263248940543237945863022630397897521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98630019783424401450595687121388414645143295 rfl
  have hInt18 : (129671155263248940543237945863022630397897521 : Int) * 1099511627776 ≤ (1075204621962 : Int) * 132602613574109193437423513705981352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33972593790684791986827826584592937454856704 rfl
  have hBridge19 : (rup (q11EdgeS004G020082P00LogArgument / pow2z q11EdgeS004G020082P00LogK)) = N3.frac (1075204621962) 1099511627776 := root129_rup_cert (1075204621962 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P00LogUp = N3.frac (537602310981) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1075204621962 : Int) * 549755813888 = (537602310981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G020082P00LogArgument / pow2z q11EdgeS004G020082P00LogK)) = q11EdgeS004G020082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P00LogY_exact : logCoordinate q11EdgeS004G020082P00LogDown = q11EdgeS004G020082P00LogY := by
  have hBridge1 : q11EdgeS004G020082P00LogDown = N3.frac (1075204621961) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1075204621961 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-24307005815 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G020082P00LogDown - (1 : Rat)) = N3.frac (-24307005815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1075204621961 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2174716249737 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G020082P00LogDown + (1 : Rat)) = N3.frac (2174716249737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-24307005815 : Int) * 1099511627776 * (2174716249737 : Int) = (-24307005815 : Int) * 1099511627776 * (2174716249737 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G020082P00LogDown - (1 : Rat)) / (q11EdgeS004G020082P00LogDown + (1 : Rat))) = N3.frac (-24307005815) (2174716249737) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G020082P00LogDown = ((q11EdgeS004G020082P00LogDown - (1 : Rat)) / (q11EdgeS004G020082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G020082P00LogDown = N3.frac (-24307005815) (2174716249737) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G020082P00LogY = N3.frac (-24307005815) (2174716249737) := rfl
  have hInt23 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-24307005815 : Int) * 2174716249737 = (-24307005815 : Int) * 2174716249737 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G020082P00LogDown = q11EdgeS004G020082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G020082P00LogH0 : Rat := ((60731436306245313479942082070893815696783314392120750359874949090341177819565079194297922798772605171821389162303876961017716 : Rat) / 60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791)
def q11EdgeS004G020082P00LogH1 : Rat := ((4280569643323466611696320193102339426369662590901010268983171433253505867548835265810202160716956933 : Rat) / 12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839)
def q11EdgeS004G020082P00LogH2 : Rat := ((2715337539474329518504931416543237755709025684459425303356104392450386881056 : Rat) / 13575476187469817355638063445337115737885498336402190516740625927594186572155)
def q11EdgeS004G020082P00LogH3 : Rat := ((82020805415315813676169536904631816220440958452957 : Rat) / 574089850327756241243153896312476329447817986664399)
def q11EdgeS004G020082P00LogH4 : Rat := ((1926985774457666417503292 : Rat) / 17341099478523926426086953)
def q11EdgeS004G020082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P00LogP1 : Rat := ((590830531690443814225 : Rat) / 4729390766870161752569169)
def q11EdgeS004G020082P00LogP2 : Rat := ((349080717177612532245156867551566312350625 : Rat) / 22367137025756736671811190765421155692772129350561)
def q11EdgeS004G020082P00LogP3 : Rat := ((206247545732930255579169927776295504623588208504258250562640625 : Rat) / 105782931330933641732244650223406096658848038984952133896680202033201453809)
def q11EdgeS004G020082P00LogP4 : Rat := ((121857347105236309240196169815286493602950817108940983526470657903817220412937890625 : Rat) / 500288818728977916286059367947643120268585563571791015537085075519537433744824240820421751631014721)
def q11EdgeS004G020082P00LogP5 : Rat := ((71997041180573732995544429377894546107061754793706911024384511381670967559176838037135038616150869140625 : Rat) / 2366061320065208209197176912771320128885629910436385618642540311208714882553468743754422680340742437809137541117224209736849)
def q11EdgeS004G020082P00LogP6 : Rat := ((42538050120857157276039461026723865088563933748542492886295532482226945451646052735885787039920501443994854199376972900390625 : Rat) / 11190028560965022287398587849569061354273219053480374212149861087572026369384306184243340432795139767646661756595355698054025811397915371031160608481)
theorem q11EdgeS004G020082P00LogH6_exact : hsum (q11EdgeS004G020082P00LogY ^ 2) 6 0 = q11EdgeS004G020082P00LogH6 := by
  have hBridge1 : q11EdgeS004G020082P00LogY = N3.frac (-24307005815) (2174716249737) := rfl
  have hInt2 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24307005815 : Int) * (-24307005815 : Int) * (4729390766870161752569169 : Int) = (590830531690443814225 : Int) * 2174716249737 * 2174716249737 := rfl
  have hBridge6 : (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) = N3.frac (590830531690443814225) (4729390766870161752569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P00LogY ^ 2) = (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) := pow_two q11EdgeS004G020082P00LogY
  have hBridge8 : (q11EdgeS004G020082P00LogY ^ 2) = N3.frac (590830531690443814225) (4729390766870161752569169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G020082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G020082P00LogH5_exact : hsum (q11EdgeS004G020082P00LogY ^ 2) 5 1 = q11EdgeS004G020082P00LogH5 := by
  have hBridge1 : q11EdgeS004G020082P00LogY = N3.frac (-24307005815) (2174716249737) := rfl
  have hInt2 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24307005815 : Int) * (-24307005815 : Int) * (4729390766870161752569169 : Int) = (590830531690443814225 : Int) * 2174716249737 * 2174716249737 := rfl
  have hBridge6 : (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) = N3.frac (590830531690443814225) (4729390766870161752569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P00LogY ^ 2) = (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) := pow_two q11EdgeS004G020082P00LogY
  have hBridge8 : (q11EdgeS004G020082P00LogY ^ 2) = N3.frac (590830531690443814225) (4729390766870161752569169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (590830531690443814225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4729390766870161752569169 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH6)) = q11EdgeS004G020082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P00LogY ^ 2) 5 0 q11EdgeS004G020082P00LogH6 q11EdgeS004G020082P00LogH5 q11EdgeS004G020082P00LogH6_exact hBridge32
theorem q11EdgeS004G020082P00LogH4_exact : hsum (q11EdgeS004G020082P00LogY ^ 2) 4 2 = q11EdgeS004G020082P00LogH4 := by
  have hBridge1 : q11EdgeS004G020082P00LogY = N3.frac (-24307005815) (2174716249737) := rfl
  have hInt2 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24307005815 : Int) * (-24307005815 : Int) * (4729390766870161752569169 : Int) = (590830531690443814225 : Int) * 2174716249737 * 2174716249737 := rfl
  have hBridge6 : (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) = N3.frac (590830531690443814225) (4729390766870161752569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P00LogY ^ 2) = (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) := pow_two q11EdgeS004G020082P00LogY
  have hBridge8 : (q11EdgeS004G020082P00LogY ^ 2) = N3.frac (590830531690443814225) (4729390766870161752569169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P00LogH4 = N3.frac (1926985774457666417503292) (17341099478523926426086953) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52023298435571779278260859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (590830531690443814225 : Int) * (1 : Int) * (52023298435571779278260859 : Int) = (590830531690443814225 : Int) * 4729390766870161752569169 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH5) = N3.frac (590830531690443814225) (52023298435571779278260859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52023298435571779278260859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17341099478523926426086953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52023298435571779278260859 + (590830531690443814225 : Int) * 9) * (17341099478523926426086953 : Int) = (1926985774457666417503292 : Int) * 9 * 52023298435571779278260859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH5)) = N3.frac (1926985774457666417503292) (17341099478523926426086953) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17341099478523926426086953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17341099478523926426086953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1926985774457666417503292 : Int) * 17341099478523926426086953 = (1926985774457666417503292 : Int) * 17341099478523926426086953 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH5)) = q11EdgeS004G020082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P00LogY ^ 2) 4 1 q11EdgeS004G020082P00LogH5 q11EdgeS004G020082P00LogH4 q11EdgeS004G020082P00LogH5_exact hBridge32
theorem q11EdgeS004G020082P00LogH3_exact : hsum (q11EdgeS004G020082P00LogY ^ 2) 3 3 = q11EdgeS004G020082P00LogH3 := by
  have hBridge1 : q11EdgeS004G020082P00LogY = N3.frac (-24307005815) (2174716249737) := rfl
  have hInt2 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24307005815 : Int) * (-24307005815 : Int) * (4729390766870161752569169 : Int) = (590830531690443814225 : Int) * 2174716249737 * 2174716249737 := rfl
  have hBridge6 : (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) = N3.frac (590830531690443814225) (4729390766870161752569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P00LogY ^ 2) = (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) := pow_two q11EdgeS004G020082P00LogY
  have hBridge8 : (q11EdgeS004G020082P00LogY ^ 2) = N3.frac (590830531690443814225) (4729390766870161752569169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P00LogH3 = N3.frac (82020805415315813676169536904631816220440958452957) (574089850327756241243153896312476329447817986664399) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P00LogH4 = N3.frac (1926985774457666417503292) (17341099478523926426086953) := rfl
  have hInt19 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17341099478523926426086953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82012835761108034463307699473210904206831140952057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (590830531690443814225 : Int) * (1926985774457666417503292 : Int) * (82012835761108034463307699473210904206831140952057 : Int) = (1138522029682744694548204488701716229973928700 : Int) * 4729390766870161752569169 * 17341099478523926426086953 := rfl
  have hBridge23 : ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH4) = N3.frac (1138522029682744694548204488701716229973928700) (82012835761108034463307699473210904206831140952057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82012835761108034463307699473210904206831140952057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (574089850327756241243153896312476329447817986664399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82012835761108034463307699473210904206831140952057 + (1138522029682744694548204488701716229973928700 : Int) * 7) * (574089850327756241243153896312476329447817986664399 : Int) = (82020805415315813676169536904631816220440958452957 : Int) * 7 * 82012835761108034463307699473210904206831140952057 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH4)) = N3.frac (82020805415315813676169536904631816220440958452957) (574089850327756241243153896312476329447817986664399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (574089850327756241243153896312476329447817986664399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (574089850327756241243153896312476329447817986664399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82020805415315813676169536904631816220440958452957 : Int) * 574089850327756241243153896312476329447817986664399 = (82020805415315813676169536904631816220440958452957 : Int) * 574089850327756241243153896312476329447817986664399 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH4)) = q11EdgeS004G020082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P00LogY ^ 2) 3 2 q11EdgeS004G020082P00LogH4 q11EdgeS004G020082P00LogH3 q11EdgeS004G020082P00LogH4_exact hBridge32
theorem q11EdgeS004G020082P00LogH2_exact : hsum (q11EdgeS004G020082P00LogY ^ 2) 2 4 = q11EdgeS004G020082P00LogH2 := by
  have hBridge1 : q11EdgeS004G020082P00LogY = N3.frac (-24307005815) (2174716249737) := rfl
  have hInt2 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24307005815 : Int) * (-24307005815 : Int) * (4729390766870161752569169 : Int) = (590830531690443814225 : Int) * 2174716249737 * 2174716249737 := rfl
  have hBridge6 : (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) = N3.frac (590830531690443814225) (4729390766870161752569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P00LogY ^ 2) = (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) := pow_two q11EdgeS004G020082P00LogY
  have hBridge8 : (q11EdgeS004G020082P00LogY ^ 2) = N3.frac (590830531690443814225) (4729390766870161752569169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P00LogH2 = N3.frac (2715337539474329518504931416543237755709025684459425303356104392450386881056) (13575476187469817355638063445337115737885498336402190516740625927594186572155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P00LogH3 = N3.frac (82020805415315813676169536904631816220440958452957) (574089850327756241243153896312476329447817986664399) := rfl
  have hInt19 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (574089850327756241243153896312476329447817986664399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2715095237493963471127612689067423147577099667280438103348125185518837314431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (590830531690443814225 : Int) * (82020805415315813676169536904631816220440958452957 : Int) * (2715095237493963471127612689067423147577099667280438103348125185518837314431 : Int) = (48460396073209475463745495162921626385203435797440001595841386309913325 : Int) * 4729390766870161752569169 * 574089850327756241243153896312476329447817986664399 := rfl
  have hBridge23 : ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH3) = N3.frac (48460396073209475463745495162921626385203435797440001595841386309913325) (2715095237493963471127612689067423147577099667280438103348125185518837314431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2715095237493963471127612689067423147577099667280438103348125185518837314431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13575476187469817355638063445337115737885498336402190516740625927594186572155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2715095237493963471127612689067423147577099667280438103348125185518837314431 + (48460396073209475463745495162921626385203435797440001595841386309913325 : Int) * 5) * (13575476187469817355638063445337115737885498336402190516740625927594186572155 : Int) = (2715337539474329518504931416543237755709025684459425303356104392450386881056 : Int) * 5 * 2715095237493963471127612689067423147577099667280438103348125185518837314431 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH3)) = N3.frac (2715337539474329518504931416543237755709025684459425303356104392450386881056) (13575476187469817355638063445337115737885498336402190516740625927594186572155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13575476187469817355638063445337115737885498336402190516740625927594186572155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13575476187469817355638063445337115737885498336402190516740625927594186572155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2715337539474329518504931416543237755709025684459425303356104392450386881056 : Int) * 13575476187469817355638063445337115737885498336402190516740625927594186572155 = (2715337539474329518504931416543237755709025684459425303356104392450386881056 : Int) * 13575476187469817355638063445337115737885498336402190516740625927594186572155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH3)) = q11EdgeS004G020082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P00LogY ^ 2) 2 3 q11EdgeS004G020082P00LogH3 q11EdgeS004G020082P00LogH2 q11EdgeS004G020082P00LogH3_exact hBridge32
theorem q11EdgeS004G020082P00LogH1_exact : hsum (q11EdgeS004G020082P00LogY ^ 2) 1 5 = q11EdgeS004G020082P00LogH1 := by
  have hBridge1 : q11EdgeS004G020082P00LogY = N3.frac (-24307005815) (2174716249737) := rfl
  have hInt2 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24307005815 : Int) * (-24307005815 : Int) * (4729390766870161752569169 : Int) = (590830531690443814225 : Int) * 2174716249737 * 2174716249737 := rfl
  have hBridge6 : (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) = N3.frac (590830531690443814225) (4729390766870161752569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P00LogY ^ 2) = (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) := pow_two q11EdgeS004G020082P00LogY
  have hBridge8 : (q11EdgeS004G020082P00LogY ^ 2) = N3.frac (590830531690443814225) (4729390766870161752569169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P00LogH1 = N3.frac (4280569643323466611696320193102339426369662590901010268983171433253505867548835265810202160716956933) (12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P00LogH2 = N3.frac (2715337539474329518504931416543237755709025684459425303356104392450386881056) (13575476187469817355638063445337115737885498336402190516740625927594186572155) := rfl
  have hInt19 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13575476187469817355638063445337115737885498336402190516740625927594186572155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (590830531690443814225 : Int) * (2715337539474329518504931416543237755709025684459425303356104392450386881056 : Int) * (12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839 : Int) = (320860864433327915590045105837175182874991453464913832554676030796712176450094346593841207164320 : Int) * 4729390766870161752569169 * 13575476187469817355638063445337115737885498336402190516740625927594186572155 := rfl
  have hBridge23 : ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH2) = N3.frac (320860864433327915590045105837175182874991453464913832554676030796712176450094346593841207164320) (12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839 + (320860864433327915590045105837175182874991453464913832554676030796712176450094346593841207164320 : Int) * 3) * (12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839 : Int) = (4280569643323466611696320193102339426369662590901010268983171433253505867548835265810202160716956933 : Int) * 3 * 12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH2)) = N3.frac (4280569643323466611696320193102339426369662590901010268983171433253505867548835265810202160716956933) (12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4280569643323466611696320193102339426369662590901010268983171433253505867548835265810202160716956933 : Int) * 12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839 = (4280569643323466611696320193102339426369662590901010268983171433253505867548835265810202160716956933 : Int) * 12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH2)) = q11EdgeS004G020082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P00LogY ^ 2) 1 4 q11EdgeS004G020082P00LogH2 q11EdgeS004G020082P00LogH1 q11EdgeS004G020082P00LogH2_exact hBridge32
theorem q11EdgeS004G020082P00LogH0_exact : hsum (q11EdgeS004G020082P00LogY ^ 2) 0 6 = q11EdgeS004G020082P00LogH0 := by
  have hBridge1 : q11EdgeS004G020082P00LogY = N3.frac (-24307005815) (2174716249737) := rfl
  have hInt2 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24307005815 : Int) * (-24307005815 : Int) * (4729390766870161752569169 : Int) = (590830531690443814225 : Int) * 2174716249737 * 2174716249737 := rfl
  have hBridge6 : (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) = N3.frac (590830531690443814225) (4729390766870161752569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P00LogY ^ 2) = (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) := pow_two q11EdgeS004G020082P00LogY
  have hBridge8 : (q11EdgeS004G020082P00LogY ^ 2) = N3.frac (590830531690443814225) (4729390766870161752569169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P00LogH0 = N3.frac (60731436306245313479942082070893815696783314392120750359874949090341177819565079194297922798772605171821389162303876961017716) (60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P00LogH1 = N3.frac (4280569643323466611696320193102339426369662590901010268983171433253505867548835265810202160716956933) (12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839) := rfl
  have hInt19 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (590830531690443814225 : Int) * (4280569643323466611696320193102339426369662590901010268983171433253505867548835265810202160716956933 : Int) * (60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791 : Int) = (2529091238302777214541309763265722052146690920186148049747769317495834026048104601074003360215934720192273628455577771925 : Int) * 4729390766870161752569169 * 12840746347377099851342190443989506753560362798342636065451850271668127466117155514390824958529377839 := rfl
  have hBridge23 : ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH1) = N3.frac (2529091238302777214541309763265722052146690920186148049747769317495834026048104601074003360215934720192273628455577771925) (60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791 + (2529091238302777214541309763265722052146690920186148049747769317495834026048104601074003360215934720192273628455577771925 : Int) * 1) * (60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791 : Int) = (60731436306245313479942082070893815696783314392120750359874949090341177819565079194297922798772605171821389162303876961017716 : Int) * 1 * 60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH1)) = N3.frac (60731436306245313479942082070893815696783314392120750359874949090341177819565079194297922798772605171821389162303876961017716) (60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60731436306245313479942082070893815696783314392120750359874949090341177819565079194297922798772605171821389162303876961017716 : Int) * 60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791 = (60731436306245313479942082070893815696783314392120750359874949090341177819565079194297922798772605171821389162303876961017716 : Int) * 60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P00LogY ^ 2) * q11EdgeS004G020082P00LogH1)) = q11EdgeS004G020082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P00LogY ^ 2) 0 5 q11EdgeS004G020082P00LogH1 q11EdgeS004G020082P00LogH0 q11EdgeS004G020082P00LogH1_exact hBridge32
theorem q11EdgeS004G020082P00LogP0_exact : (q11EdgeS004G020082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P00LogP0 := by
  have hBridge1 : q11EdgeS004G020082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G020082P00LogP1_exact : (q11EdgeS004G020082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P00LogP1 := by
  have hBridge1 : q11EdgeS004G020082P00LogP1 = N3.frac (590830531690443814225) (4729390766870161752569169) := rfl
  have hBridge2 : q11EdgeS004G020082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P00LogY = N3.frac (-24307005815) (2174716249737) := rfl
  have hInt4 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24307005815 : Int) * (-24307005815 : Int) * (4729390766870161752569169 : Int) = (590830531690443814225 : Int) * 2174716249737 * 2174716249737 := rfl
  have hBridge8 : (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) = N3.frac (590830531690443814225) (4729390766870161752569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P00LogY ^ 2) = (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) := pow_two q11EdgeS004G020082P00LogY
  have hBridge10 : (q11EdgeS004G020082P00LogY ^ 2) = N3.frac (590830531690443814225) (4729390766870161752569169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (590830531690443814225 : Int) * (4729390766870161752569169 : Int) = (590830531690443814225 : Int) * 1 * 4729390766870161752569169 := rfl
  have hBridge15 : (q11EdgeS004G020082P00LogP0 * (q11EdgeS004G020082P00LogY ^ 2)) = N3.frac (590830531690443814225) (4729390766870161752569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (590830531690443814225 : Int) * 4729390766870161752569169 = (590830531690443814225 : Int) * 4729390766870161752569169 := rfl
  have hBridge19 : (q11EdgeS004G020082P00LogP0 * (q11EdgeS004G020082P00LogY ^ 2)) = q11EdgeS004G020082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P00LogY ^ 2) 0 q11EdgeS004G020082P00LogP0 q11EdgeS004G020082P00LogP1 q11EdgeS004G020082P00LogP0_exact hBridge19
theorem q11EdgeS004G020082P00LogP2_exact : (q11EdgeS004G020082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P00LogP2 := by
  have hBridge1 : q11EdgeS004G020082P00LogP2 = N3.frac (349080717177612532245156867551566312350625) (22367137025756736671811190765421155692772129350561) := rfl
  have hBridge2 : q11EdgeS004G020082P00LogP1 = N3.frac (590830531690443814225) (4729390766870161752569169) := rfl
  have hBridge3 : q11EdgeS004G020082P00LogY = N3.frac (-24307005815) (2174716249737) := rfl
  have hInt4 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24307005815 : Int) * (-24307005815 : Int) * (4729390766870161752569169 : Int) = (590830531690443814225 : Int) * 2174716249737 * 2174716249737 := rfl
  have hBridge8 : (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) = N3.frac (590830531690443814225) (4729390766870161752569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P00LogY ^ 2) = (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) := pow_two q11EdgeS004G020082P00LogY
  have hBridge10 : (q11EdgeS004G020082P00LogY ^ 2) = N3.frac (590830531690443814225) (4729390766870161752569169) := hBridge9.trans hBridge8
  have hInt11 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22367137025756736671811190765421155692772129350561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (590830531690443814225 : Int) * (590830531690443814225 : Int) * (22367137025756736671811190765421155692772129350561 : Int) = (349080717177612532245156867551566312350625 : Int) * 4729390766870161752569169 * 4729390766870161752569169 := rfl
  have hBridge15 : (q11EdgeS004G020082P00LogP1 * (q11EdgeS004G020082P00LogY ^ 2)) = N3.frac (349080717177612532245156867551566312350625) (22367137025756736671811190765421155692772129350561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22367137025756736671811190765421155692772129350561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22367137025756736671811190765421155692772129350561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (349080717177612532245156867551566312350625 : Int) * 22367137025756736671811190765421155692772129350561 = (349080717177612532245156867551566312350625 : Int) * 22367137025756736671811190765421155692772129350561 := rfl
  have hBridge19 : (q11EdgeS004G020082P00LogP1 * (q11EdgeS004G020082P00LogY ^ 2)) = q11EdgeS004G020082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P00LogY ^ 2) 1 q11EdgeS004G020082P00LogP1 q11EdgeS004G020082P00LogP2 q11EdgeS004G020082P00LogP1_exact hBridge19
theorem q11EdgeS004G020082P00LogP3_exact : (q11EdgeS004G020082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P00LogP3 := by
  have hBridge1 : q11EdgeS004G020082P00LogP3 = N3.frac (206247545732930255579169927776295504623588208504258250562640625) (105782931330933641732244650223406096658848038984952133896680202033201453809) := rfl
  have hBridge2 : q11EdgeS004G020082P00LogP2 = N3.frac (349080717177612532245156867551566312350625) (22367137025756736671811190765421155692772129350561) := rfl
  have hBridge3 : q11EdgeS004G020082P00LogY = N3.frac (-24307005815) (2174716249737) := rfl
  have hInt4 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24307005815 : Int) * (-24307005815 : Int) * (4729390766870161752569169 : Int) = (590830531690443814225 : Int) * 2174716249737 * 2174716249737 := rfl
  have hBridge8 : (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) = N3.frac (590830531690443814225) (4729390766870161752569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P00LogY ^ 2) = (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) := pow_two q11EdgeS004G020082P00LogY
  have hBridge10 : (q11EdgeS004G020082P00LogY ^ 2) = N3.frac (590830531690443814225) (4729390766870161752569169) := hBridge9.trans hBridge8
  have hInt11 : (22367137025756736671811190765421155692772129350561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (105782931330933641732244650223406096658848038984952133896680202033201453809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (349080717177612532245156867551566312350625 : Int) * (590830531690443814225 : Int) * (105782931330933641732244650223406096658848038984952133896680202033201453809 : Int) = (206247545732930255579169927776295504623588208504258250562640625 : Int) * 22367137025756736671811190765421155692772129350561 * 4729390766870161752569169 := rfl
  have hBridge15 : (q11EdgeS004G020082P00LogP2 * (q11EdgeS004G020082P00LogY ^ 2)) = N3.frac (206247545732930255579169927776295504623588208504258250562640625) (105782931330933641732244650223406096658848038984952133896680202033201453809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (105782931330933641732244650223406096658848038984952133896680202033201453809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (105782931330933641732244650223406096658848038984952133896680202033201453809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (206247545732930255579169927776295504623588208504258250562640625 : Int) * 105782931330933641732244650223406096658848038984952133896680202033201453809 = (206247545732930255579169927776295504623588208504258250562640625 : Int) * 105782931330933641732244650223406096658848038984952133896680202033201453809 := rfl
  have hBridge19 : (q11EdgeS004G020082P00LogP2 * (q11EdgeS004G020082P00LogY ^ 2)) = q11EdgeS004G020082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P00LogY ^ 2) 2 q11EdgeS004G020082P00LogP2 q11EdgeS004G020082P00LogP3 q11EdgeS004G020082P00LogP2_exact hBridge19
theorem q11EdgeS004G020082P00LogP4_exact : (q11EdgeS004G020082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P00LogP4 := by
  have hBridge1 : q11EdgeS004G020082P00LogP4 = N3.frac (121857347105236309240196169815286493602950817108940983526470657903817220412937890625) (500288818728977916286059367947643120268585563571791015537085075519537433744824240820421751631014721) := rfl
  have hBridge2 : q11EdgeS004G020082P00LogP3 = N3.frac (206247545732930255579169927776295504623588208504258250562640625) (105782931330933641732244650223406096658848038984952133896680202033201453809) := rfl
  have hBridge3 : q11EdgeS004G020082P00LogY = N3.frac (-24307005815) (2174716249737) := rfl
  have hInt4 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24307005815 : Int) * (-24307005815 : Int) * (4729390766870161752569169 : Int) = (590830531690443814225 : Int) * 2174716249737 * 2174716249737 := rfl
  have hBridge8 : (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) = N3.frac (590830531690443814225) (4729390766870161752569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P00LogY ^ 2) = (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) := pow_two q11EdgeS004G020082P00LogY
  have hBridge10 : (q11EdgeS004G020082P00LogY ^ 2) = N3.frac (590830531690443814225) (4729390766870161752569169) := hBridge9.trans hBridge8
  have hInt11 : (105782931330933641732244650223406096658848038984952133896680202033201453809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (500288818728977916286059367947643120268585563571791015537085075519537433744824240820421751631014721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (206247545732930255579169927776295504623588208504258250562640625 : Int) * (590830531690443814225 : Int) * (500288818728977916286059367947643120268585563571791015537085075519537433744824240820421751631014721 : Int) = (121857347105236309240196169815286493602950817108940983526470657903817220412937890625 : Int) * 105782931330933641732244650223406096658848038984952133896680202033201453809 * 4729390766870161752569169 := rfl
  have hBridge15 : (q11EdgeS004G020082P00LogP3 * (q11EdgeS004G020082P00LogY ^ 2)) = N3.frac (121857347105236309240196169815286493602950817108940983526470657903817220412937890625) (500288818728977916286059367947643120268585563571791015537085075519537433744824240820421751631014721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (500288818728977916286059367947643120268585563571791015537085075519537433744824240820421751631014721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500288818728977916286059367947643120268585563571791015537085075519537433744824240820421751631014721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121857347105236309240196169815286493602950817108940983526470657903817220412937890625 : Int) * 500288818728977916286059367947643120268585563571791015537085075519537433744824240820421751631014721 = (121857347105236309240196169815286493602950817108940983526470657903817220412937890625 : Int) * 500288818728977916286059367947643120268585563571791015537085075519537433744824240820421751631014721 := rfl
  have hBridge19 : (q11EdgeS004G020082P00LogP3 * (q11EdgeS004G020082P00LogY ^ 2)) = q11EdgeS004G020082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P00LogY ^ 2) 3 q11EdgeS004G020082P00LogP3 q11EdgeS004G020082P00LogP4 q11EdgeS004G020082P00LogP3_exact hBridge19
theorem q11EdgeS004G020082P00LogP5_exact : (q11EdgeS004G020082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P00LogP5 := by
  have hBridge1 : q11EdgeS004G020082P00LogP5 = N3.frac (71997041180573732995544429377894546107061754793706911024384511381670967559176838037135038616150869140625) (2366061320065208209197176912771320128885629910436385618642540311208714882553468743754422680340742437809137541117224209736849) := rfl
  have hBridge2 : q11EdgeS004G020082P00LogP4 = N3.frac (121857347105236309240196169815286493602950817108940983526470657903817220412937890625) (500288818728977916286059367947643120268585563571791015537085075519537433744824240820421751631014721) := rfl
  have hBridge3 : q11EdgeS004G020082P00LogY = N3.frac (-24307005815) (2174716249737) := rfl
  have hInt4 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24307005815 : Int) * (-24307005815 : Int) * (4729390766870161752569169 : Int) = (590830531690443814225 : Int) * 2174716249737 * 2174716249737 := rfl
  have hBridge8 : (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) = N3.frac (590830531690443814225) (4729390766870161752569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P00LogY ^ 2) = (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) := pow_two q11EdgeS004G020082P00LogY
  have hBridge10 : (q11EdgeS004G020082P00LogY ^ 2) = N3.frac (590830531690443814225) (4729390766870161752569169) := hBridge9.trans hBridge8
  have hInt11 : (500288818728977916286059367947643120268585563571791015537085075519537433744824240820421751631014721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2366061320065208209197176912771320128885629910436385618642540311208714882553468743754422680340742437809137541117224209736849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121857347105236309240196169815286493602950817108940983526470657903817220412937890625 : Int) * (590830531690443814225 : Int) * (2366061320065208209197176912771320128885629910436385618642540311208714882553468743754422680340742437809137541117224209736849 : Int) = (71997041180573732995544429377894546107061754793706911024384511381670967559176838037135038616150869140625 : Int) * 500288818728977916286059367947643120268585563571791015537085075519537433744824240820421751631014721 * 4729390766870161752569169 := rfl
  have hBridge15 : (q11EdgeS004G020082P00LogP4 * (q11EdgeS004G020082P00LogY ^ 2)) = N3.frac (71997041180573732995544429377894546107061754793706911024384511381670967559176838037135038616150869140625) (2366061320065208209197176912771320128885629910436385618642540311208714882553468743754422680340742437809137541117224209736849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2366061320065208209197176912771320128885629910436385618642540311208714882553468743754422680340742437809137541117224209736849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2366061320065208209197176912771320128885629910436385618642540311208714882553468743754422680340742437809137541117224209736849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71997041180573732995544429377894546107061754793706911024384511381670967559176838037135038616150869140625 : Int) * 2366061320065208209197176912771320128885629910436385618642540311208714882553468743754422680340742437809137541117224209736849 = (71997041180573732995544429377894546107061754793706911024384511381670967559176838037135038616150869140625 : Int) * 2366061320065208209197176912771320128885629910436385618642540311208714882553468743754422680340742437809137541117224209736849 := rfl
  have hBridge19 : (q11EdgeS004G020082P00LogP4 * (q11EdgeS004G020082P00LogY ^ 2)) = q11EdgeS004G020082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P00LogY ^ 2) 4 q11EdgeS004G020082P00LogP4 q11EdgeS004G020082P00LogP5 q11EdgeS004G020082P00LogP4_exact hBridge19
theorem q11EdgeS004G020082P00LogP6_exact : (q11EdgeS004G020082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P00LogP6 := by
  have hBridge1 : q11EdgeS004G020082P00LogP6 = N3.frac (42538050120857157276039461026723865088563933748542492886295532482226945451646052735885787039920501443994854199376972900390625) (11190028560965022287398587849569061354273219053480374212149861087572026369384306184243340432795139767646661756595355698054025811397915371031160608481) := rfl
  have hBridge2 : q11EdgeS004G020082P00LogP5 = N3.frac (71997041180573732995544429377894546107061754793706911024384511381670967559176838037135038616150869140625) (2366061320065208209197176912771320128885629910436385618642540311208714882553468743754422680340742437809137541117224209736849) := rfl
  have hBridge3 : q11EdgeS004G020082P00LogY = N3.frac (-24307005815) (2174716249737) := rfl
  have hInt4 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24307005815 : Int) * (-24307005815 : Int) * (4729390766870161752569169 : Int) = (590830531690443814225 : Int) * 2174716249737 * 2174716249737 := rfl
  have hBridge8 : (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) = N3.frac (590830531690443814225) (4729390766870161752569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P00LogY ^ 2) = (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) := pow_two q11EdgeS004G020082P00LogY
  have hBridge10 : (q11EdgeS004G020082P00LogY ^ 2) = N3.frac (590830531690443814225) (4729390766870161752569169) := hBridge9.trans hBridge8
  have hInt11 : (2366061320065208209197176912771320128885629910436385618642540311208714882553468743754422680340742437809137541117224209736849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11190028560965022287398587849569061354273219053480374212149861087572026369384306184243340432795139767646661756595355698054025811397915371031160608481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71997041180573732995544429377894546107061754793706911024384511381670967559176838037135038616150869140625 : Int) * (590830531690443814225 : Int) * (11190028560965022287398587849569061354273219053480374212149861087572026369384306184243340432795139767646661756595355698054025811397915371031160608481 : Int) = (42538050120857157276039461026723865088563933748542492886295532482226945451646052735885787039920501443994854199376972900390625 : Int) * 2366061320065208209197176912771320128885629910436385618642540311208714882553468743754422680340742437809137541117224209736849 * 4729390766870161752569169 := rfl
  have hBridge15 : (q11EdgeS004G020082P00LogP5 * (q11EdgeS004G020082P00LogY ^ 2)) = N3.frac (42538050120857157276039461026723865088563933748542492886295532482226945451646052735885787039920501443994854199376972900390625) (11190028560965022287398587849569061354273219053480374212149861087572026369384306184243340432795139767646661756595355698054025811397915371031160608481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11190028560965022287398587849569061354273219053480374212149861087572026369384306184243340432795139767646661756595355698054025811397915371031160608481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11190028560965022287398587849569061354273219053480374212149861087572026369384306184243340432795139767646661756595355698054025811397915371031160608481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42538050120857157276039461026723865088563933748542492886295532482226945451646052735885787039920501443994854199376972900390625 : Int) * 11190028560965022287398587849569061354273219053480374212149861087572026369384306184243340432795139767646661756595355698054025811397915371031160608481 = (42538050120857157276039461026723865088563933748542492886295532482226945451646052735885787039920501443994854199376972900390625 : Int) * 11190028560965022287398587849569061354273219053480374212149861087572026369384306184243340432795139767646661756595355698054025811397915371031160608481 := rfl
  have hBridge19 : (q11EdgeS004G020082P00LogP5 * (q11EdgeS004G020082P00LogY ^ 2)) = q11EdgeS004G020082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P00LogY ^ 2) 5 q11EdgeS004G020082P00LogP5 q11EdgeS004G020082P00LogP6 q11EdgeS004G020082P00LogP5_exact hBridge19
def q11EdgeS004G020082P00LogPositive : QI := ⟨((1499667058497 : Rat) / 1099511627776), ((1499667058499 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G020082P00LogPositive_exact : logPos q11EdgeS004G020082P00LogArgument q11EdgeS004G020082P00LogK = q11EdgeS004G020082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G020082P00LogArgument q11EdgeS004G020082P00LogK q11EdgeS004G020082P00LogDown q11EdgeS004G020082P00LogUp q11EdgeS004G020082P00LogY q11EdgeS004G020082P00LogH0 q11EdgeS004G020082P00LogP6 q11EdgeS004G020082P00LogPositive
    q11EdgeS004G020082P00LogDown_exact q11EdgeS004G020082P00LogUp_exact q11EdgeS004G020082P00LogY_exact q11EdgeS004G020082P00LogH0_exact q11EdgeS004G020082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P00LogDown = N3.frac (1075204621961) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G020082P00LogUp = N3.frac (537602310981) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G020082P00LogY = N3.frac (-24307005815) (2174716249737) := rfl
  have hBridge7 : q11EdgeS004G020082P00LogH0 = N3.frac (60731436306245313479942082070893815696783314392120750359874949090341177819565079194297922798772605171821389162303876961017716) (60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791) := rfl
  have hBridge8 : q11EdgeS004G020082P00LogP6 = N3.frac (42538050120857157276039461026723865088563933748542492886295532482226945451646052735885787039920501443994854199376972900390625) (11190028560965022287398587849569061354273219053480374212149861087572026369384306184243340432795139767646661756595355698054025811397915371031160608481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1075204621961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1075204621960 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G020082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2174716249737 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2174716249736 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-24307005815 : Int) * 1 < (0 : Int) * 2174716249737 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24307005814 rfl
  have hBridge16 : q11EdgeS004G020082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G020082P00LogY) = N3.frac (24307005815) (2174716249737) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-24307005815) (2174716249737))
  have hInt18 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (132068141349246287441598658400950632181307625137921714395208959084641639901354767557822179472585977092055617398894265076020463608010106967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-24307005815 : Int) * (60731436306245313479942082070893815696783314392120750359874949090341177819565079194297922798772605171821389162303876961017716 : Int) * (132068141349246287441598658400950632181307625137921714395208959084641639901354767557822179472585977092055617398894265076020463608010106967 : Int) = (-1476199375449206955573450074760423220389250299724252269179643730211751969594117400746735124312186788774161580509498316088502151130018540 : Int) * 2174716249737 * 60728907215007010702727540761130549974731167701200564211825201321023681985539031089696848795412389237101196888675421383245791 := rfl
  have hBridge22 : (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogH0) = N3.frac (-1476199375449206955573450074760423220389250299724252269179643730211751969594117400746735124312186788774161580509498316088502151130018540) (132068141349246287441598658400950632181307625137921714395208959084641639901354767557822179472585977092055617398894265076020463608010106967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (132068141349246287441598658400950632181307625137921714395208959084641639901354767557822179472585977092055617398894265076020463608010106967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132068141349246287441598658400950632181307625137921714395208959084641639901354767557822179472585977092055617398894265076020463608010106967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1476199375449206955573450074760423220389250299724252269179643730211751969594117400746735124312186788774161580509498316088502151130018540 : Int) * (132068141349246287441598658400950632181307625137921714395208959084641639901354767557822179472585977092055617398894265076020463608010106967 : Int) = (-2952398750898413911146900149520846440778500599448504538359287460423503939188234801493470248624373577548323161018996632177004302260037080 : Int) * 1 * 132068141349246287441598658400950632181307625137921714395208959084641639901354767557822179472585977092055617398894265076020463608010106967 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogH0)) = N3.frac (-2952398750898413911146900149520846440778500599448504538359287460423503939188234801493470248624373577548323161018996632177004302260037080) (132068141349246287441598658400950632181307625137921714395208959084641639901354767557822179472585977092055617398894265076020463608010106967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11190028560965022287398587849569061354273219053480374212149861087572026369384306184243340432795139767646661756595355698054025811397915371031160608481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24335136946551772138484078361924564619948313279239532244177911924590145324897110218701413867025624839897297821430392669103604761378272985108592489042323276219497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24307005815 : Int) * (42538050120857157276039461026723865088563933748542492886295532482226945451646052735885787039920501443994854199376972900390625 : Int) * (24335136946551772138484078361924564619948313279239532244177911924590145324897110218701413867025624839897297821430392669103604761378272985108592489042323276219497 : Int) = (1033972631646436374693060739346042859106999027625097122361781641854011747242848405172972484755199265736898817854333249666892337646484375 : Int) * 2174716249737 * 11190028560965022287398587849569061354273219053480374212149861087572026369384306184243340432795139767646661756595355698054025811397915371031160608481 := rfl
  have hBridge32 : ((-q11EdgeS004G020082P00LogY) * q11EdgeS004G020082P00LogP6) = N3.frac (1033972631646436374693060739346042859106999027625097122361781641854011747242848405172972484755199265736898817854333249666892337646484375) (24335136946551772138484078361924564619948313279239532244177911924590145324897110218701413867025624839897297821430392669103604761378272985108592489042323276219497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2174716249737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-24307005815 : Int) * (-24307005815 : Int) * (4729390766870161752569169 : Int) = (590830531690443814225 : Int) * 2174716249737 * 2174716249737 := rfl
  have hBridge37 : (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) = N3.frac (590830531690443814225) (4729390766870161752569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G020082P00LogY ^ 2) = (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogY) := pow_two q11EdgeS004G020082P00LogY
  have hBridge39 : (q11EdgeS004G020082P00LogY ^ 2) = N3.frac (590830531690443814225) (4729390766870161752569169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4729390766870161752569169 - (590830531690443814225 : Int) * 1) * (4729390766870161752569169 : Int) = (4728799936338471308754944 : Int) * 1 * 4729390766870161752569169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G020082P00LogY ^ 2)) = N3.frac (4728799936338471308754944) (4729390766870161752569169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24335136946551772138484078361924564619948313279239532244177911924590145324897110218701413867025624839897297821430392669103604761378272985108592489042323276219497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4729390766870161752569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24332096820960626273352532449793576852381256284449255323273982516278648626579295147399868932351902386392707906476223491498262563109820287738578980743869546627072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4728799936338471308754944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1033972631646436374693060739346042859106999027625097122361781641854011747242848405172972484755199265736898817854333249666892337646484375 : Int) * 4729390766870161752569169 * (24332096820960626273352532449793576852381256284449255323273982516278648626579295147399868932351902386392707906476223491498262563109820287738578980743869546627072 : Int) = (1033972631646436374693060739346042859106999027625097122361781641854011747242848405172972484755199265736898817854333249666892337646484375 : Int) * 24335136946551772138484078361924564619948313279239532244177911924590145324897110218701413867025624839897297821430392669103604761378272985108592489042323276219497 * (4728799936338471308754944 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G020082P00LogY) * q11EdgeS004G020082P00LogP6) / ((1 : Rat) - (q11EdgeS004G020082P00LogY ^ 2))) = N3.frac (1033972631646436374693060739346042859106999027625097122361781641854011747242848405172972484755199265736898817854333249666892337646484375) (24332096820960626273352532449793576852381256284449255323273982516278648626579295147399868932351902386392707906476223491498262563109820287738578980743869546627072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24332096820960626273352532449793576852381256284449255323273982516278648626579295147399868932351902386392707906476223491498262563109820287738578980743869546627072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12166048410480313136676266224896788426190628142224627661636991258139324313289647573699934466175951193196353953238111745749131281554910143869289490371934773313536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1033972631646436374693060739346042859106999027625097122361781641854011747242848405172972484755199265736898817854333249666892337646484375 : Int) * (12166048410480313136676266224896788426190628142224627661636991258139324313289647573699934466175951193196353953238111745749131281554910143869289490371934773313536 : Int) = (1033972631646436374693060739346042859106999027625097122361781641854011747242848405172972484755199265736898817854333249666892337646484375 : Int) * 1 * 24332096820960626273352532449793576852381256284449255323273982516278648626579295147399868932351902386392707906476223491498262563109820287738578980743869546627072 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G020082P00LogY) * q11EdgeS004G020082P00LogP6) / ((1 : Rat) - (q11EdgeS004G020082P00LogY ^ 2)))) = N3.frac (1033972631646436374693060739346042859106999027625097122361781641854011747242848405172972484755199265736898817854333249666892337646484375) (12166048410480313136676266224896788426190628142224627661636991258139324313289647573699934466175951193196353953238111745749131281554910143869289490371934773313536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G020082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G020082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G020082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G020082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((537602310981 : Int) * 1099511627776 - (1075204621961 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G020082P00LogUp - q11EdgeS004G020082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075204621961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1075204621961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1075204621961 : Int) = (1 : Int) * 1099511627776 * (1075204621961 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G020082P00LogUp - q11EdgeS004G020082P00LogDown) / q11EdgeS004G020082P00LogDown) = N3.frac (1) (1075204621961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (132068141349246287441598658400950632181307625137921714395208959084641639901354767557822179472585977092055617398894265076020463608010106967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12166048410480313136676266224896788426190628142224627661636991258139324313289647573699934466175951193196353953238111745749131281554910143869289490371934773313536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2952398750898413911146900149520846440778500599448504538359287460423503939188234801493470248624373577548323161018996632177004302260037080 : Int) * 12166048410480313136676266224896788426190628142224627661636991258139324313289647573699934466175951193196353953238111745749131281554910143869289490371934773313536 - (1033972631646436374693060739346042859106999027625097122361781641854011747242848405172972484755199265736898817854333249666892337646484375 : Int) * 132068141349246287441598658400950632181307625137921714395208959084641639901354767557822179472585977092055617398894265076020463608010106967) * (936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272 : Int) = (-20941954537941302872074108367715799293565556284784968787075619020148213089599014076212599057082507435387595713258598793345865494126763173337392334552251889282155 : Int) * 132068141349246287441598658400950632181307625137921714395208959084641639901354767557822179472585977092055617398894265076020463608010106967 * 12166048410480313136676266224896788426190628142224627661636991258139324313289647573699934466175951193196353953238111745749131281554910143869289490371934773313536 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P00LogY) * q11EdgeS004G020082P00LogP6) / ((1 : Rat) - (q11EdgeS004G020082P00LogY ^ 2))))) = N3.frac (-20941954537941302872074108367715799293565556284784968787075619020148213089599014076212599057082507435387595713258598793345865494126763173337392334552251889282155) (936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G020082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (446694244197361045610462426813627581032122786975525059674286044538845048963214332187125660846494790018138529967944433413831285800804176844566007022208679936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-20941954537941302872074108367715799293565556284784968787075619020148213089599014076212599057082507435387595713258598793345865494126763173337392334552251889282155 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272) * (446694244197361045610462426813627581032122786975525059674286044538845048963214332187125660846494790018138529967944433413831285800804176844566007022208679936000000000000000000000 : Int) = (609263809786422069429399011736735079245459145641094909825924902772087715405474745201701885945183367384158022375246074698593278522775889322589196738398247961242269499687351780249 : Int) * 936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P00LogY) * q11EdgeS004G020082P00LogP6) / ((1 : Rat) - (q11EdgeS004G020082P00LogY ^ 2))))) + ((q11EdgeS004G020082P00LogK : Rat) * L2.lo)) = N3.frac (609263809786422069429399011736735079245459145641094909825924902772087715405474745201701885945183367384158022375246074698593278522775889322589196738398247961242269499687351780249) (446694244197361045610462426813627581032122786975525059674286044538845048963214332187125660846494790018138529967944433413831285800804176844566007022208679936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (132068141349246287441598658400950632181307625137921714395208959084641639901354767557822179472585977092055617398894265076020463608010106967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12166048410480313136676266224896788426190628142224627661636991258139324313289647573699934466175951193196353953238111745749131281554910143869289490371934773313536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2952398750898413911146900149520846440778500599448504538359287460423503939188234801493470248624373577548323161018996632177004302260037080 : Int) * 12166048410480313136676266224896788426190628142224627661636991258139324313289647573699934466175951193196353953238111745749131281554910143869289490371934773313536 + (1033972631646436374693060739346042859106999027625097122361781641854011747242848405172972484755199265736898817854333249666892337646484375 : Int) * 132068141349246287441598658400950632181307625137921714395208959084641639901354767557822179472585977092055617398894265076020463608010106967) * (936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272 : Int) = (-20941954537941302872073949135930525742363853553431109496475316542297958824642170361839753539273432036733199075495946492658942011708813606016943633132254330688405 : Int) * 132068141349246287441598658400950632181307625137921714395208959084641639901354767557822179472585977092055617398894265076020463608010106967 * 12166048410480313136676266224896788426190628142224627661636991258139324313289647573699934466175951193196353953238111745749131281554910143869289490371934773313536 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P00LogY) * q11EdgeS004G020082P00LogP6) / ((1 : Rat) - (q11EdgeS004G020082P00LogY ^ 2))))) = N3.frac (-20941954537941302872073949135930525742363853553431109496475316542297958824642170361839753539273432036733199075495946492658942011708813606016943633132254330688405) (936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1075204621961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20941954537941302872073949135930525742363853553431109496475316542297958824642170361839753539273432036733199075495946492658942011708813606016943633132254330688405 : Int) * 1075204621961 + (1 : Int) * 936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272) * (936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272 : Int) = (-20941954537070040129640385305436704177759091512298194717621733818095962180769292887142341864002476952212444950452361379353844608731334676061367456910978040796053 : Int) * 936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272 * 1075204621961 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P00LogY) * q11EdgeS004G020082P00LogP6) / ((1 : Rat) - (q11EdgeS004G020082P00LogY ^ 2))))) + ((q11EdgeS004G020082P00LogUp - q11EdgeS004G020082P00LogDown) / q11EdgeS004G020082P00LogDown)) = N3.frac (-20941954537070040129640385305436704177759091512298194717621733818095962180769292887142341864002476952212444950452361379353844608731334676061367456910978040796053) (936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G020082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (446694244197361045610462426813627581032122786975525059674286044538845048963214332187125660846494790018138529967944433413831285800804176844566007022208679936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20941954537070040129640385305436704177759091512298194717621733818095962180769292887142341864002476952212444950452361379353844608731334676061367456910978040796053 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272) * (446694244197361045610462426813627581032122786975525059674286044538845048963214332187125660846494790018138529967944433413831285800804176844566007022208679936000000000000000000000 : Int) = (609263809786837519880442757978062872051538347230260063084767009560701437047359462114364255261917031043027260594792075130485797231097507262596116167700811633614120744383624608871 : Int) * 936785727606984111524072499317052708816678366951296329946048326876727972123302863174894953895548241876119254399334604422683108679728081077935290758638977545142272 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P00LogY) * q11EdgeS004G020082P00LogP6) / ((1 : Rat) - (q11EdgeS004G020082P00LogY ^ 2))))) + ((q11EdgeS004G020082P00LogUp - q11EdgeS004G020082P00LogDown) / q11EdgeS004G020082P00LogDown)) + ((q11EdgeS004G020082P00LogK : Rat) * L2.hi)) = N3.frac (609263809786837519880442757978062872051538347230260063084767009560701437047359462114364255261917031043027260594792075130485797231097507262596116167700811633614120744383624608871) (446694244197361045610462426813627581032122786975525059674286044538845048963214332187125660846494790018138529967944433413831285800804176844566007022208679936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (446694244197361045610462426813627581032122786975525059674286044538845048963214332187125660846494790018138529967944433413831285800804176844566007022208679936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1499667058497 : Int) * 446694244197361045610462426813627581032122786975525059674286044538845048963214332187125660846494790018138529967944433413831285800804176844566007022208679936000000000000000000000 ≤ (609263809786422069429399011736735079245459145641094909825924902772087715405474745201701885945183367384158022375246074698593278522775889322589196738398247961242269499687351780249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279118460754553596530300876382047869035110007763681329525813270990991849563117686107575779819127784528929321139139954026535793524362743236230467089498880505717278980309436596224 rfl
  have hInt115 : (609263809786422069429399011736735079245459145641094909825924902772087715405474745201701885945183367384158022375246074698593278522775889322589196738398247961242269499687351780249 : Int) * 1099511627776 < ((1499667058497 : Int)+1) * 446694244197361045610462426813627581032122786975525059674286044538845048963214332187125660846494790018138529967944433413831285800804176844566007022208679936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167575783442807449080161550431579711997012779211843730148472773547853199400096646079549881027367005489209208828804479387295492276441433608335539932709799430282721019690563403775 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P00LogY) * q11EdgeS004G020082P00LogP6) / ((1 : Rat) - (q11EdgeS004G020082P00LogY ^ 2))))) + ((q11EdgeS004G020082P00LogK : Rat) * L2.lo))) = N3.frac (1499667058497) 1099511627776 := root129_rdn_cert (1499667058497 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (446694244197361045610462426813627581032122786975525059674286044538845048963214332187125660846494790018138529967944433413831285800804176844566007022208679936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1499667058499 : Int)-1) * 446694244197361045610462426813627581032122786975525059674286044538845048963214332187125660846494790018138529967944433413831285800804176844566007022208679936000000000000000000000 < (609263809786837519880442757978062872051538347230260063084767009560701437047359462114364255261917031043027260594792075130485797231097507262596116167700811633614120744383624608871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289216818244575378907241641369825935684410885314152169969420251410171233778262267263157563992045088816925785751737789875939605870530460807407195886748721388247903498684539600895 rfl
  have hInt119 : (609263809786837519880442757978062872051538347230260063084767009560701437047359462114364255261917031043027260594792075130485797231097507262596116167700811633614120744383624608871 : Int) * 1099511627776 ≤ (1499667058499 : Int) * 446694244197361045610462426813627581032122786975525059674286044538845048963214332187125660846494790018138529967944433413831285800804176844566007022208679936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157477425952785666703220785443801645347711901661372889704865793128673815184952064923968096854449701201212744216206643537891679930273716037158811135459958547752096501315460399104 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P00LogY) * q11EdgeS004G020082P00LogP6) / ((1 : Rat) - (q11EdgeS004G020082P00LogY ^ 2))))) + ((q11EdgeS004G020082P00LogUp - q11EdgeS004G020082P00LogDown) / q11EdgeS004G020082P00LogDown)) + ((q11EdgeS004G020082P00LogK : Rat) * L2.hi))) = N3.frac (1499667058499) 1099511627776 := root129_rup_cert (1499667058499 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G020082P00LogPositive.lo = N3.frac (1499667058497) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G020082P00LogPositive.hi = N3.frac (1499667058499) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1499667058497 : Int) * 1099511627776 = (1499667058497 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P00LogY) * q11EdgeS004G020082P00LogP6) / ((1 : Rat) - (q11EdgeS004G020082P00LogY ^ 2))))) + ((q11EdgeS004G020082P00LogK : Rat) * L2.lo))) = q11EdgeS004G020082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1499667058499 : Int) * 1099511627776 = (1499667058499 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G020082P00LogY * q11EdgeS004G020082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P00LogY) * q11EdgeS004G020082P00LogP6) / ((1 : Rat) - (q11EdgeS004G020082P00LogY ^ 2))))) + ((q11EdgeS004G020082P00LogUp - q11EdgeS004G020082P00LogDown) / q11EdgeS004G020082P00LogDown)) + ((q11EdgeS004G020082P00LogK : Rat) * L2.hi))) = q11EdgeS004G020082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G020082P00LogValue : QI := ⟨((1499667058497 : Rat) / 1099511627776), ((1499667058499 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G020082P00LogValue_exact : logI q11EdgeS004G020082P00LogArgument = q11EdgeS004G020082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G020082P00LogArgument q11EdgeS004G020082P00LogK q11EdgeS004G020082P00LogPositive q11EdgeS004G020082P00LogValue q11EdgeS004G020082P00LogK_exact q11EdgeS004G020082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P00LogArgument = N3.frac (129671155263248940543237945863022630397897521) (33150653393527298359355878426495338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33150653393527298359355878426495338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33150653393527298359355878426495338024999999 rfl
  have hInt7 : (0 : Int) * 33150653393527298359355878426495338025000000 < (129671155263248940543237945863022630397897521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129671155263248940543237945863022630397897520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G020082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P00LogPositive.lo = N3.frac (1499667058497) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G020082P00LogPositive.hi = N3.frac (1499667058499) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G020082P00LogValue.lo = N3.frac (1499667058497) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G020082P00LogValue.hi = N3.frac (1499667058499) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1499667058497 : Int) * 1099511627776 = (1499667058497 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G020082P00LogPositive.lo = q11EdgeS004G020082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1499667058499 : Int) * 1099511627776 = (1499667058499 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G020082P00LogPositive.hi = q11EdgeS004G020082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G020082P00AtanMagnitude : Rat := ((3492928101344855444013 : Rat) / 1485718485850000000000)
def q11EdgeS004G020082P00AtanReduced : Rat := ((1485718485850000000000 : Rat) / 3492928101344855444013)
def q11EdgeS004G020082P00AtanRatio : Rat := ((-521491129644855444013 : Rat) / 8471574688539710888026)
def q11EdgeS004G020082P00AtanDown : Rat := ((-33841734383 : Rat) / 549755813888)
def q11EdgeS004G020082P00AtanUp : Rat := ((-67683468765 : Rat) / 1099511627776)
def q11EdgeS004G020082P00AtanIndex : Nat := 2
theorem q11EdgeS004G020082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G020082P00AtanArgument = q11EdgeS004G020082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G020082P00AtanArgument = N3.frac (3492928101344855444013) (1485718485850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1485718485850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485718485849999999999 rfl
  have hInt5 : (0 : Int) * 1485718485850000000000 ≤ (3492928101344855444013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3492928101344855444013 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G020082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G020082P00AtanMagnitude = N3.frac (3492928101344855444013) (1485718485850000000000) := rfl
  have hInt8 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3492928101344855444013 : Int) * 1485718485850000000000 = (3492928101344855444013 : Int) * 1485718485850000000000 := rfl
  have hBridge11 : q11EdgeS004G020082P00AtanArgument = q11EdgeS004G020082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G020082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G020082P00AtanMagnitude = q11EdgeS004G020082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G020082P00AtanMagnitude = N3.frac (3492928101344855444013) (1485718485850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1485718485850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485718485849999999999 rfl
  have hInt5 : (1 : Int) * 1485718485850000000000 < (3492928101344855444013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2007209615494855444012 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G020082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3492928101344855444013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3492928101344855444013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1485718485850000000000 * (3492928101344855444013 : Int) = (1485718485850000000000 : Int) * 1 * (3492928101344855444013 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G020082P00AtanMagnitude) = N3.frac (1485718485850000000000) (3492928101344855444013) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G020082P00AtanReduced = N3.frac (1485718485850000000000) (3492928101344855444013) := rfl
  have hInt14 : (3492928101344855444013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3492928101344855444013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1485718485850000000000 : Int) * 3492928101344855444013 = (1485718485850000000000 : Int) * 3492928101344855444013 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G020082P00AtanMagnitude) = q11EdgeS004G020082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G020082P00AtanIndex_exact : atIdx q11EdgeS004G020082P00AtanReduced = q11EdgeS004G020082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G020082P00AtanReduced = N3.frac (1485718485850000000000) (3492928101344855444013) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3492928101344855444013 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3492928101344855444012 rfl
  have hInt12 : (1 : Int) * 3492928101344855444013 ≤ (1485718485850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8392819785455144555987 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3492928101344855444013 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3492928101344855444012 rfl
  have hInt24 : (3 : Int) * 3492928101344855444013 ≤ (1485718485850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1406963582765433667961 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (3492928101344855444013 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3492928101344855444012 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1485718485850000000000 : Int) * 8 < (5 : Int) * 3492928101344855444013 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5578892619924277220064 rfl
  have hBridge37 : q11EdgeS004G020082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G020082P00AtanIndex]
theorem q11EdgeS004G020082P00AtanRatio_exact : (q11EdgeS004G020082P00AtanReduced - (q11EdgeS004G020082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G020082P00AtanReduced * ((q11EdgeS004G020082P00AtanIndex : Rat) / 4)) = q11EdgeS004G020082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G020082P00AtanReduced = N3.frac (1485718485850000000000) (3492928101344855444013) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G020082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G020082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G020082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G020082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3492928101344855444013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6985856202689710888026 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1485718485850000000000 : Int) * 2 - (1 : Int) * 3492928101344855444013) * (6985856202689710888026 : Int) = (-521491129644855444013 : Int) * 3492928101344855444013 * 2 := rfl
  have hBridge16 : (q11EdgeS004G020082P00AtanReduced - ((q11EdgeS004G020082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-521491129644855444013) (6985856202689710888026) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3492928101344855444013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3492928101344855444013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1485718485850000000000 : Int) * (1 : Int) * (3492928101344855444013 : Int) = (742859242925000000000 : Int) * 3492928101344855444013 * 2 := rfl
  have hBridge22 : (q11EdgeS004G020082P00AtanReduced * ((q11EdgeS004G020082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (742859242925000000000) (3492928101344855444013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3492928101344855444013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3492928101344855444013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3492928101344855444013 + (742859242925000000000 : Int) * 1) * (3492928101344855444013 : Int) = (4235787344269855444013 : Int) * 1 * 3492928101344855444013 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G020082P00AtanReduced * ((q11EdgeS004G020082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4235787344269855444013) (3492928101344855444013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6985856202689710888026 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3492928101344855444013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8471574688539710888026 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4235787344269855444013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-521491129644855444013 : Int) * 3492928101344855444013 * (8471574688539710888026 : Int) = (-521491129644855444013 : Int) * 6985856202689710888026 * (4235787344269855444013 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082P00AtanReduced - ((q11EdgeS004G020082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P00AtanReduced * ((q11EdgeS004G020082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-521491129644855444013) (8471574688539710888026) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G020082P00AtanRatio = N3.frac (-521491129644855444013) (8471574688539710888026) := rfl
  have hInt35 : (8471574688539710888026 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8471574688539710888026 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-521491129644855444013 : Int) * 8471574688539710888026 = (-521491129644855444013 : Int) * 8471574688539710888026 := rfl
  have hBridge38 : ((q11EdgeS004G020082P00AtanReduced - ((q11EdgeS004G020082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P00AtanReduced * ((q11EdgeS004G020082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G020082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G020082P00AtanDown_exact : rdn q11EdgeS004G020082P00AtanRatio = q11EdgeS004G020082P00AtanDown := by
  have hBridge1 : q11EdgeS004G020082P00AtanRatio = N3.frac (-521491129644855444013) (8471574688539710888026) := rfl
  have hInt2 : 0 < (8471574688539710888026 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-67683468766 : Int) * 8471574688539710888026 ≤ (-521491129644855444013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4053642009429030690828 rfl
  have hInt4 : (-521491129644855444013 : Int) * 1099511627776 < ((-67683468766 : Int)+1) * 8471574688539710888026 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4417932679110680197197 rfl
  have hBridge5 : (rdn q11EdgeS004G020082P00AtanRatio) = N3.frac (-67683468766) 1099511627776 := root129_rdn_cert (-67683468766 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P00AtanDown = N3.frac (-33841734383) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-67683468766 : Int) * 549755813888 = (-33841734383 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G020082P00AtanRatio) = q11EdgeS004G020082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G020082P00AtanUp_exact : rup q11EdgeS004G020082P00AtanRatio = q11EdgeS004G020082P00AtanUp := by
  have hBridge1 : q11EdgeS004G020082P00AtanRatio = N3.frac (-521491129644855444013) (8471574688539710888026) := rfl
  have hInt2 : 0 < (8471574688539710888026 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-67683468765 : Int)-1) * 8471574688539710888026 < (-521491129644855444013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4053642009429030690827 rfl
  have hInt4 : (-521491129644855444013 : Int) * 1099511627776 ≤ (-67683468765 : Int) * 8471574688539710888026 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4417932679110680197198 rfl
  have hBridge5 : (rup q11EdgeS004G020082P00AtanRatio) = N3.frac (-67683468765) 1099511627776 := root129_rup_cert (-67683468765 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P00AtanUp = N3.frac (-67683468765) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-67683468765 : Int) * 1099511627776 = (-67683468765 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G020082P00AtanRatio) = q11EdgeS004G020082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G020082P00AtanH0 : Rat := ((8726777051774930167960408353444124004333750711982972556195798385529801951705017913443222859423604652488183689676693644517 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G020082P00AtanH1 : Rat := ((9615121130818907945730854247751871241672076324434277528377267855324278545006632253593897545075387 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G020082P00AtanH2 : Rat := ((19080009717035126654511234399670977392737905121273623722639810216363760037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G020082P00AtanH3 : Rat := ((9016471657119195142309701645870231305256455968255 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G020082P00AtanH4 : Rat := ((3314238637065784510925783 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G020082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P00AtanP1 : Rat := ((1145262986049524390689 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G020082P00AtanP2 : Rat := ((1311627307215073099123082139981116709894721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G020082P00AtanP3 : Rat := ((1502158206445231504910855341868709249986786929120238434862652769 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G020082P00AtanP4 : Rat := ((1720366193032263748668161015572865397673556675230508426908317449411080127786903667841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G020082P00AtanP5 : Rat := ((1970271723330782862611129027294906035466084570216318891767481978814751882382761191539938495409764769132449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G020082P00AtanP6 : Rat := ((2256479277190754753541372393499218953394451387934434502378344858797875764931390470527669940997745568647933194804817291863367361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G020082P00AtanH6_exact : hsum (-q11EdgeS004G020082P00AtanDown ^ 2) 6 0 = q11EdgeS004G020082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G020082P00AtanDown = N3.frac (-33841734383) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33841734383 : Int) * (-33841734383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1145262986049524390689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P00AtanDown ^ 2) = (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) := pow_two q11EdgeS004G020082P00AtanDown
  have hBridge8 : (q11EdgeS004G020082P00AtanDown ^ 2) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P00AtanDown ^ 2)) = N3.frac (-1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G020082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G020082P00AtanH5_exact : hsum (-q11EdgeS004G020082P00AtanDown ^ 2) 5 1 = q11EdgeS004G020082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G020082P00AtanDown = N3.frac (-33841734383) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33841734383 : Int) * (-33841734383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1145262986049524390689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P00AtanDown ^ 2) = (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) := pow_two q11EdgeS004G020082P00AtanDown
  have hBridge8 : (q11EdgeS004G020082P00AtanDown ^ 2) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P00AtanDown ^ 2)) = N3.frac (-1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1145262986049524390689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH6)) = q11EdgeS004G020082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P00AtanDown ^ 2) 5 0 q11EdgeS004G020082P00AtanH6 q11EdgeS004G020082P00AtanH5 q11EdgeS004G020082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_df34dafa5d9f8805 : q11EdgeS004G020082P00AtanH4 = N3.frac (3314238637065784510925783) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G020082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P00AtanH4_exact : hsum (-q11EdgeS004G020082P00AtanDown ^ 2) 4 2 = q11EdgeS004G020082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G020082P00AtanDown = N3.frac (-33841734383) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33841734383 : Int) * (-33841734383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1145262986049524390689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P00AtanDown ^ 2) = (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) := pow_two q11EdgeS004G020082P00AtanDown
  have hBridge8 : (q11EdgeS004G020082P00AtanDown ^ 2) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P00AtanDown ^ 2)) = N3.frac (-1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P00AtanH4 = N3.frac (3314238637065784510925783) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_df34dafa5d9f8805
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1145262986049524390689 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1145262986049524390689 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH5) = N3.frac (-1145262986049524390689) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1145262986049524390689 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3314238637065784510925783 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH5)) = N3.frac (3314238637065784510925783) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3314238637065784510925783 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3314238637065784510925783 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH5)) = q11EdgeS004G020082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P00AtanDown ^ 2) 4 1 q11EdgeS004G020082P00AtanH5 q11EdgeS004G020082P00AtanH4 q11EdgeS004G020082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2e6d5e82747a2e7d : q11EdgeS004G020082P00AtanH3 = N3.frac (9016471657119195142309701645870231305256455968255) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G020082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P00AtanH3_exact : hsum (-q11EdgeS004G020082P00AtanDown ^ 2) 3 3 = q11EdgeS004G020082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G020082P00AtanDown = N3.frac (-33841734383) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33841734383 : Int) * (-33841734383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1145262986049524390689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P00AtanDown ^ 2) = (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) := pow_two q11EdgeS004G020082P00AtanDown
  have hBridge8 : (q11EdgeS004G020082P00AtanDown ^ 2) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P00AtanDown ^ 2)) = N3.frac (-1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P00AtanH3 = N3.frac (9016471657119195142309701645870231305256455968255) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2e6d5e82747a2e7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P00AtanH4 = N3.frac (3314238637065784510925783) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_df34dafa5d9f8805
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1145262986049524390689 : Int) * (3314238637065784510925783 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3795674837966666296514036651681411266375234487 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH4) = N3.frac (-3795674837966666296514036651681411266375234487) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3795674837966666296514036651681411266375234487 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9016471657119195142309701645870231305256455968255 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH4)) = N3.frac (9016471657119195142309701645870231305256455968255) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9016471657119195142309701645870231305256455968255 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9016471657119195142309701645870231305256455968255 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH4)) = q11EdgeS004G020082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P00AtanDown ^ 2) 3 2 q11EdgeS004G020082P00AtanH4 q11EdgeS004G020082P00AtanH3 q11EdgeS004G020082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a7bb7120b361273c : q11EdgeS004G020082P00AtanH2 = N3.frac (19080009717035126654511234399670977392737905121273623722639810216363760037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G020082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P00AtanH2_exact : hsum (-q11EdgeS004G020082P00AtanDown ^ 2) 2 4 = q11EdgeS004G020082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G020082P00AtanDown = N3.frac (-33841734383) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33841734383 : Int) * (-33841734383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1145262986049524390689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P00AtanDown ^ 2) = (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) := pow_two q11EdgeS004G020082P00AtanDown
  have hBridge8 : (q11EdgeS004G020082P00AtanDown ^ 2) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P00AtanDown ^ 2)) = N3.frac (-1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P00AtanH2 = N3.frac (19080009717035126654511234399670977392737905121273623722639810216363760037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a7bb7120b361273c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P00AtanH3 = N3.frac (9016471657119195142309701645870231305256455968255) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2e6d5e82747a2e7d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1145262986049524390689 : Int) * (9016471657119195142309701645870231305256455968255 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-10326231253663232851581770112187432291313789916537561654141386401577695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH3) = N3.frac (-10326231253663232851581770112187432291313789916537561654141386401577695) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-10326231253663232851581770112187432291313789916537561654141386401577695 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19080009717035126654511234399670977392737905121273623722639810216363760037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH3)) = N3.frac (19080009717035126654511234399670977392737905121273623722639810216363760037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19080009717035126654511234399670977392737905121273623722639810216363760037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19080009717035126654511234399670977392737905121273623722639810216363760037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH3)) = q11EdgeS004G020082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P00AtanDown ^ 2) 2 3 q11EdgeS004G020082P00AtanH3 q11EdgeS004G020082P00AtanH2 q11EdgeS004G020082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2e3ed298b13766de : q11EdgeS004G020082P00AtanH1 = N3.frac (9615121130818907945730854247751871241672076324434277528377267855324278545006632253593897545075387) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G020082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P00AtanH1_exact : hsum (-q11EdgeS004G020082P00AtanDown ^ 2) 1 5 = q11EdgeS004G020082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G020082P00AtanDown = N3.frac (-33841734383) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33841734383 : Int) * (-33841734383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1145262986049524390689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P00AtanDown ^ 2) = (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) := pow_two q11EdgeS004G020082P00AtanDown
  have hBridge8 : (q11EdgeS004G020082P00AtanDown ^ 2) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P00AtanDown ^ 2)) = N3.frac (-1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P00AtanH1 = N3.frac (9615121130818907945730854247751871241672076324434277528377267855324278545006632253593897545075387) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e3ed298b13766de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P00AtanH2 = N3.frac (19080009717035126654511234399670977392737905121273623722639810216363760037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a7bb7120b361273c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1145262986049524390689 : Int) * (19080009717035126654511234399670977392737905121273623722639810216363760037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-21851628902385590074810090630287712883094469792026961032236273717376858417742102955013433095493 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH2) = N3.frac (-21851628902385590074810090630287712883094469792026961032236273717376858417742102955013433095493) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-21851628902385590074810090630287712883094469792026961032236273717376858417742102955013433095493 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9615121130818907945730854247751871241672076324434277528377267855324278545006632253593897545075387 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH2)) = N3.frac (9615121130818907945730854247751871241672076324434277528377267855324278545006632253593897545075387) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9615121130818907945730854247751871241672076324434277528377267855324278545006632253593897545075387 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9615121130818907945730854247751871241672076324434277528377267855324278545006632253593897545075387 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH2)) = q11EdgeS004G020082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P00AtanDown ^ 2) 1 4 q11EdgeS004G020082P00AtanH2 q11EdgeS004G020082P00AtanH1 q11EdgeS004G020082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6753bf800f4fc95b : q11EdgeS004G020082P00AtanH0 = N3.frac (8726777051774930167960408353444124004333750711982972556195798385529801951705017913443222859423604652488183689676693644517) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G020082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P00AtanH0_exact : hsum (-q11EdgeS004G020082P00AtanDown ^ 2) 0 6 = q11EdgeS004G020082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G020082P00AtanDown = N3.frac (-33841734383) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33841734383 : Int) * (-33841734383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1145262986049524390689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P00AtanDown ^ 2) = (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) := pow_two q11EdgeS004G020082P00AtanDown
  have hBridge8 : (q11EdgeS004G020082P00AtanDown ^ 2) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P00AtanDown ^ 2)) = N3.frac (-1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P00AtanH0 = N3.frac (8726777051774930167960408353444124004333750711982972556195798385529801951705017913443222859423604652488183689676693644517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6753bf800f4fc95b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P00AtanH1 = N3.frac (9615121130818907945730854247751871241672076324434277528377267855324278545006632253593897545075387) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e3ed298b13766de
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1145262986049524390689 : Int) * (9615121130818907945730854247751871241672076324434277528377267855324278545006632253593897545075387 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-11011842337509542154591579163723793080732268635444896888415159795729308342203511744004825259674240017094133453745871643 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH1) = N3.frac (-11011842337509542154591579163723793080732268635444896888415159795729308342203511744004825259674240017094133453745871643) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-11011842337509542154591579163723793080732268635444896888415159795729308342203511744004825259674240017094133453745871643 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8726777051774930167960408353444124004333750711982972556195798385529801951705017913443222859423604652488183689676693644517 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH1)) = N3.frac (8726777051774930167960408353444124004333750711982972556195798385529801951705017913443222859423604652488183689676693644517) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8726777051774930167960408353444124004333750711982972556195798385529801951705017913443222859423604652488183689676693644517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8726777051774930167960408353444124004333750711982972556195798385529801951705017913443222859423604652488183689676693644517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P00AtanDown ^ 2)) * q11EdgeS004G020082P00AtanH1)) = q11EdgeS004G020082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P00AtanDown ^ 2) 0 5 q11EdgeS004G020082P00AtanH1 q11EdgeS004G020082P00AtanH0 q11EdgeS004G020082P00AtanH1_exact hBridge33
theorem q11EdgeS004G020082P00AtanP0_exact : (q11EdgeS004G020082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G020082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_315d0909878c3ef0 : q11EdgeS004G020082P00AtanP1 = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G020082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P00AtanP1_exact : (q11EdgeS004G020082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G020082P00AtanP1 = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_315d0909878c3ef0
  have hBridge2 : q11EdgeS004G020082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P00AtanDown = N3.frac (-33841734383) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33841734383 : Int) * (-33841734383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1145262986049524390689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P00AtanDown ^ 2) = (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) := pow_two q11EdgeS004G020082P00AtanDown
  have hBridge10 : (q11EdgeS004G020082P00AtanDown ^ 2) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1145262986049524390689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1145262986049524390689 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P00AtanP0 * (q11EdgeS004G020082P00AtanDown ^ 2)) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1145262986049524390689 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1145262986049524390689 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P00AtanP0 * (q11EdgeS004G020082P00AtanDown ^ 2)) = q11EdgeS004G020082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P00AtanDown ^ 2) 0 q11EdgeS004G020082P00AtanP0 q11EdgeS004G020082P00AtanP1 q11EdgeS004G020082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_03a5a9db64870ff3 : q11EdgeS004G020082P00AtanP2 = N3.frac (1311627307215073099123082139981116709894721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G020082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P00AtanP2_exact : (q11EdgeS004G020082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G020082P00AtanP2 = N3.frac (1311627307215073099123082139981116709894721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_03a5a9db64870ff3
  have hBridge2 : q11EdgeS004G020082P00AtanP1 = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_315d0909878c3ef0
  have hBridge3 : q11EdgeS004G020082P00AtanDown = N3.frac (-33841734383) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33841734383 : Int) * (-33841734383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1145262986049524390689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P00AtanDown ^ 2) = (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) := pow_two q11EdgeS004G020082P00AtanDown
  have hBridge10 : (q11EdgeS004G020082P00AtanDown ^ 2) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1145262986049524390689 : Int) * (1145262986049524390689 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1311627307215073099123082139981116709894721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P00AtanP1 * (q11EdgeS004G020082P00AtanDown ^ 2)) = N3.frac (1311627307215073099123082139981116709894721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1311627307215073099123082139981116709894721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1311627307215073099123082139981116709894721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P00AtanP1 * (q11EdgeS004G020082P00AtanDown ^ 2)) = q11EdgeS004G020082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P00AtanDown ^ 2) 1 q11EdgeS004G020082P00AtanP1 q11EdgeS004G020082P00AtanP2 q11EdgeS004G020082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d90de371300a7568 : q11EdgeS004G020082P00AtanP3 = N3.frac (1502158206445231504910855341868709249986786929120238434862652769) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G020082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P00AtanP3_exact : (q11EdgeS004G020082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G020082P00AtanP3 = N3.frac (1502158206445231504910855341868709249986786929120238434862652769) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d90de371300a7568
  have hBridge2 : q11EdgeS004G020082P00AtanP2 = N3.frac (1311627307215073099123082139981116709894721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_03a5a9db64870ff3
  have hBridge3 : q11EdgeS004G020082P00AtanDown = N3.frac (-33841734383) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33841734383 : Int) * (-33841734383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1145262986049524390689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P00AtanDown ^ 2) = (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) := pow_two q11EdgeS004G020082P00AtanDown
  have hBridge10 : (q11EdgeS004G020082P00AtanDown ^ 2) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1311627307215073099123082139981116709894721 : Int) * (1145262986049524390689 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1502158206445231504910855341868709249986786929120238434862652769 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P00AtanP2 * (q11EdgeS004G020082P00AtanDown ^ 2)) = N3.frac (1502158206445231504910855341868709249986786929120238434862652769) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1502158206445231504910855341868709249986786929120238434862652769 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1502158206445231504910855341868709249986786929120238434862652769 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P00AtanP2 * (q11EdgeS004G020082P00AtanDown ^ 2)) = q11EdgeS004G020082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P00AtanDown ^ 2) 2 q11EdgeS004G020082P00AtanP2 q11EdgeS004G020082P00AtanP3 q11EdgeS004G020082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c76faae7a13a9354 : q11EdgeS004G020082P00AtanP4 = N3.frac (1720366193032263748668161015572865397673556675230508426908317449411080127786903667841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G020082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P00AtanP4_exact : (q11EdgeS004G020082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G020082P00AtanP4 = N3.frac (1720366193032263748668161015572865397673556675230508426908317449411080127786903667841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c76faae7a13a9354
  have hBridge2 : q11EdgeS004G020082P00AtanP3 = N3.frac (1502158206445231504910855341868709249986786929120238434862652769) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d90de371300a7568
  have hBridge3 : q11EdgeS004G020082P00AtanDown = N3.frac (-33841734383) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33841734383 : Int) * (-33841734383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1145262986049524390689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P00AtanDown ^ 2) = (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) := pow_two q11EdgeS004G020082P00AtanDown
  have hBridge10 : (q11EdgeS004G020082P00AtanDown ^ 2) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1502158206445231504910855341868709249986786929120238434862652769 : Int) * (1145262986049524390689 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1720366193032263748668161015572865397673556675230508426908317449411080127786903667841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P00AtanP3 * (q11EdgeS004G020082P00AtanDown ^ 2)) = N3.frac (1720366193032263748668161015572865397673556675230508426908317449411080127786903667841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1720366193032263748668161015572865397673556675230508426908317449411080127786903667841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1720366193032263748668161015572865397673556675230508426908317449411080127786903667841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P00AtanP3 * (q11EdgeS004G020082P00AtanDown ^ 2)) = q11EdgeS004G020082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P00AtanDown ^ 2) 3 q11EdgeS004G020082P00AtanP3 q11EdgeS004G020082P00AtanP4 q11EdgeS004G020082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_314a92a73908fae5 : q11EdgeS004G020082P00AtanP5 = N3.frac (1970271723330782862611129027294906035466084570216318891767481978814751882382761191539938495409764769132449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G020082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P00AtanP5_exact : (q11EdgeS004G020082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G020082P00AtanP5 = N3.frac (1970271723330782862611129027294906035466084570216318891767481978814751882382761191539938495409764769132449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_314a92a73908fae5
  have hBridge2 : q11EdgeS004G020082P00AtanP4 = N3.frac (1720366193032263748668161015572865397673556675230508426908317449411080127786903667841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c76faae7a13a9354
  have hBridge3 : q11EdgeS004G020082P00AtanDown = N3.frac (-33841734383) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33841734383 : Int) * (-33841734383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1145262986049524390689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P00AtanDown ^ 2) = (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) := pow_two q11EdgeS004G020082P00AtanDown
  have hBridge10 : (q11EdgeS004G020082P00AtanDown ^ 2) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1720366193032263748668161015572865397673556675230508426908317449411080127786903667841 : Int) * (1145262986049524390689 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1970271723330782862611129027294906035466084570216318891767481978814751882382761191539938495409764769132449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P00AtanP4 * (q11EdgeS004G020082P00AtanDown ^ 2)) = N3.frac (1970271723330782862611129027294906035466084570216318891767481978814751882382761191539938495409764769132449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1970271723330782862611129027294906035466084570216318891767481978814751882382761191539938495409764769132449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1970271723330782862611129027294906035466084570216318891767481978814751882382761191539938495409764769132449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P00AtanP4 * (q11EdgeS004G020082P00AtanDown ^ 2)) = q11EdgeS004G020082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P00AtanDown ^ 2) 4 q11EdgeS004G020082P00AtanP4 q11EdgeS004G020082P00AtanP5 q11EdgeS004G020082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_20c1b649bc0e37f4 : q11EdgeS004G020082P00AtanP6 = N3.frac (2256479277190754753541372393499218953394451387934434502378344858797875764931390470527669940997745568647933194804817291863367361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G020082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P00AtanP6_exact : (q11EdgeS004G020082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G020082P00AtanP6 = N3.frac (2256479277190754753541372393499218953394451387934434502378344858797875764931390470527669940997745568647933194804817291863367361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_20c1b649bc0e37f4
  have hBridge2 : q11EdgeS004G020082P00AtanP5 = N3.frac (1970271723330782862611129027294906035466084570216318891767481978814751882382761191539938495409764769132449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_314a92a73908fae5
  have hBridge3 : q11EdgeS004G020082P00AtanDown = N3.frac (-33841734383) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33841734383 : Int) * (-33841734383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1145262986049524390689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P00AtanDown ^ 2) = (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanDown) := pow_two q11EdgeS004G020082P00AtanDown
  have hBridge10 : (q11EdgeS004G020082P00AtanDown ^ 2) = N3.frac (1145262986049524390689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1970271723330782862611129027294906035466084570216318891767481978814751882382761191539938495409764769132449 : Int) * (1145262986049524390689 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2256479277190754753541372393499218953394451387934434502378344858797875764931390470527669940997745568647933194804817291863367361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P00AtanP5 * (q11EdgeS004G020082P00AtanDown ^ 2)) = N3.frac (2256479277190754753541372393499218953394451387934434502378344858797875764931390470527669940997745568647933194804817291863367361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2256479277190754753541372393499218953394451387934434502378344858797875764931390470527669940997745568647933194804817291863367361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2256479277190754753541372393499218953394451387934434502378344858797875764931390470527669940997745568647933194804817291863367361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P00AtanP5 * (q11EdgeS004G020082P00AtanDown ^ 2)) = q11EdgeS004G020082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P00AtanDown ^ 2) 5 q11EdgeS004G020082P00AtanP5 q11EdgeS004G020082P00AtanP6 q11EdgeS004G020082P00AtanP5_exact hBridge19
def q11EdgeS004G020082P00AtanSeries : QI := ⟨((-1160351338272458988581814424441115855223283175673714239769480250200104428080125047876724622911485907601933795529889788453085745830878421094954090990393218087 : Rat) / (45045 * 2 ^ 507)), ((-1160351338255293034159324073341981973014757976159031819777400672603135642108266147025666274783135616685937906169721983792960206215223639623324473443781323737 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G020082P00AtanShifted : QI := ⟨((723871331152224510963560669145139031812354113204000871197430989845756102300193608210907614725942822059906574444582229516492652515459671682333712659278270220788456044350089 : Rat) / (4295825958251953125 * 2 ^ 507)), ((144774266230772316790058705479161266238664297374936052193587077707775069321970905535186365942287649404915725989832293868791920319824915107086167772099830880435675055367243 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G020082P00AtanPositive : QI := ⟨((420688941251173409039359473912083813276214433433948873536095108002005622918866537155453427702729131637239469957380916443957816385734950503438826660971823029317374742780853 : Rat) / (859165191650390625 * 2 ^ 507)), ((2103444706257504118192529854271821333446044919862249880730496457316673350935382451658056145177549809061801833349883501781073272875530937095304088566206305939920590768977271 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G020082P00AtanValue : QI := ⟨((1284921059225 : Rat) / 1099511627776), ((1284921059227 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_39242505621ebdc5 : q11EdgeS004G020082P00AtanSeries.lo = N3.frac (-1160351338272458988581814424441115855223283175673714239769480250200104428080125047876724622911485907601933795529889788453085745830878421094954090990393218087) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_578be340edcf25cf : q11EdgeS004G020082P00AtanSeries.hi = N3.frac (-1160351338255293034159324073341981973014757976159031819777400672603135642108266147025666274783135616685937906169721983792960206215223639623324473443781323737) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P00AtanSeries_exact : atser q11EdgeS004G020082P00AtanRatio = q11EdgeS004G020082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G020082P00AtanRatio q11EdgeS004G020082P00AtanDown q11EdgeS004G020082P00AtanUp q11EdgeS004G020082P00AtanH0 q11EdgeS004G020082P00AtanP6 q11EdgeS004G020082P00AtanSeries
    q11EdgeS004G020082P00AtanDown_exact q11EdgeS004G020082P00AtanUp_exact q11EdgeS004G020082P00AtanH0_exact q11EdgeS004G020082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P00AtanDown = N3.frac (-33841734383) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G020082P00AtanUp = N3.frac (-67683468765) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G020082P00AtanH0 = N3.frac (8726777051774930167960408353444124004333750711982972556195798385529801951705017913443222859423604652488183689676693644517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6753bf800f4fc95b
  have hBridge7 : q11EdgeS004G020082P00AtanP6 = N3.frac (2256479277190754753541372393499218953394451387934434502378344858797875764931390470527669940997745568647933194804817291863367361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_20c1b649bc0e37f4
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-33841734383 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33841734382 rfl
  have hBridge11 : q11EdgeS004G020082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-33841734383 : Int) * (8726777051774930167960408353444124004333750711982972556195798385529801951705017913443222859423604652488183689676693644517 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-295329271005827025442489716357470427786777132477064892465556749903719788380196210195002432960087377129908132472151565463408538328011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanH0) = N3.frac (-295329271005827025442489716357470427786777132477064892465556749903719788380196210195002432960087377129908132472151565463408538328011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G020082P00AtanDown) = N3.frac (33841734383) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-33841734383) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (33841734383 : Int) * (2256479277190754753541372393499218953394451387934434502378344858797875764931390470527669940997745568647933194804817291863367361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (76363172339433352792641753142089523738734280096482823448798728482611352321441062522454795995138987535998647620513222320085465358913673263 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G020082P00AtanDown) * q11EdgeS004G020082P00AtanP6) = N3.frac (76363172339433352792641753142089523738734280096482823448798728482611352321441062522454795995138987535998647620513222320085465358913673263) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (76363172339433352792641753142089523738734280096482823448798728482611352321441062522454795995138987535998647620513222320085465358913673263 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (76363172339433352792641753142089523738734280096482823448798728482611352321441062522454795995138987535998647620513222320085465358913673263 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G020082P00AtanDown) * q11EdgeS004G020082P00AtanP6) / (13 : Rat)) = N3.frac (76363172339433352792641753142089523738734280096482823448798728482611352321441062522454795995138987535998647620513222320085465358913673263) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-295329271005827025442489716357470427786777132477064892465556749903719788380196210195002432960087377129908132472151565463408538328011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (76363172339433352792641753142089523738734280096482823448798728482611352321441062522454795995138987535998647620513222320085465358913673263 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1160351338272458988581814424441115855223283175673714239769480250200104428080125047876724622911485907601933795529889788453085745830878421094954090990393218087 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanH0) - (((-q11EdgeS004G020082P00AtanDown) * q11EdgeS004G020082P00AtanP6) / (13 : Rat))) = N3.frac (-1160351338272458988581814424441115855223283175673714239769480250200104428080125047876724622911485907601933795529889788453085745830878421094954090990393218087) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-295329271005827025442489716357470427786777132477064892465556749903719788380196210195002432960087377129908132472151565463408538328011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (76363172339433352792641753142089523738734280096482823448798728482611352321441062522454795995138987535998647620513222320085465358913673263 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1160351338272458459385030112167981002215933900993314730340919181574137927904936663380053035324922626990197549216706163982457735674247742902679153718637505497 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanH0) + (((-q11EdgeS004G020082P00AtanDown) * q11EdgeS004G020082P00AtanP6) / (13 : Rat))) = N3.frac (-1160351338272458459385030112167981002215933900993314730340919181574137927904936663380053035324922626990197549216706163982457735674247742902679153718637505497) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-67683468765 : Int) * 549755813888 - (-33841734383 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G020082P00AtanUp - q11EdgeS004G020082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1160351338272458459385030112167981002215933900993314730340919181574137927904936663380053035324922626990197549216706163982457735674247742902679153718637505497 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1160351338255293034159324073341981973014757976159031819777400672603135642108266147025666274783135616685937906169721983792960206215223639623324473443781323737 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanH0) + (((-q11EdgeS004G020082P00AtanDown) * q11EdgeS004G020082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P00AtanUp - q11EdgeS004G020082P00AtanDown)) = N3.frac (-1160351338255293034159324073341981973014757976159031819777400672603135642108266147025666274783135616685937906169721983792960206215223639623324473443781323737) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G020082P00AtanSeries.lo = N3.frac (-1160351338272458988581814424441115855223283175673714239769480250200104428080125047876724622911485907601933795529889788453085745830878421094954090990393218087) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39242505621ebdc5
  have hBridge53 : q11EdgeS004G020082P00AtanSeries.hi = N3.frac (-1160351338255293034159324073341981973014757976159031819777400672603135642108266147025666274783135616685937906169721983792960206215223639623324473443781323737) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_578be340edcf25cf
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1160351338272458988581814424441115855223283175673714239769480250200104428080125047876724622911485907601933795529889788453085745830878421094954090990393218087 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1160351338272458988581814424441115855223283175673714239769480250200104428080125047876724622911485907601933795529889788453085745830878421094954090990393218087 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanH0) - (((-q11EdgeS004G020082P00AtanDown) * q11EdgeS004G020082P00AtanP6) / (13 : Rat))) = q11EdgeS004G020082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1160351338255293034159324073341981973014757976159031819777400672603135642108266147025666274783135616685937906169721983792960206215223639623324473443781323737 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1160351338255293034159324073341981973014757976159031819777400672603135642108266147025666274783135616685937906169721983792960206215223639623324473443781323737 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G020082P00AtanDown * q11EdgeS004G020082P00AtanH0) + (((-q11EdgeS004G020082P00AtanDown) * q11EdgeS004G020082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P00AtanUp - q11EdgeS004G020082P00AtanDown)) = q11EdgeS004G020082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_35eb174ea96cf0d0 : q11EdgeS004G020082P00AtanShifted.lo = N3.frac (723871331152224510963560669145139031812354113204000871197430989845756102300193608210907614725942822059906574444582229516492652515459671682333712659278270220788456044350089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ae9001e131fdbfa : q11EdgeS004G020082P00AtanShifted.hi = N3.frac (144774266230772316790058705479161266238664297374936052193587077707775069321970905535186365942287649404915725989832293868791920319824915107086167772099830880435675055367243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P00AtanShifted_exact : atanS q11EdgeS004G020082P00AtanReduced = q11EdgeS004G020082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G020082P00AtanReduced q11EdgeS004G020082P00AtanRatio q11EdgeS004G020082P00AtanIndex q11EdgeS004G020082P00AtanSeries q11EdgeS004G020082P00AtanShifted
    q11EdgeS004G020082P00AtanIndex_exact q11EdgeS004G020082P00AtanRatio_exact q11EdgeS004G020082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G020082P00AtanSeries.lo = N3.frac (-1160351338272458988581814424441115855223283175673714239769480250200104428080125047876724622911485907601933795529889788453085745830878421094954090990393218087) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39242505621ebdc5
  have hBridge9 : q11EdgeS004G020082P00AtanSeries.hi = N3.frac (-1160351338255293034159324073341981973014757976159031819777400672603135642108266147025666274783135616685937906169721983792960206215223639623324473443781323737) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_578be340edcf25cf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1160351338272458988581814424441115855223283175673714239769480250200104428080125047876724622911485907601933795529889788453085745830878421094954090990393218087 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (723871331152224510963560669145139031812354113204000871197430989845756102300193608210907614725942822059906574444582229516492652515459671682333712659278270220788456044350089 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G020082P00AtanSeries.lo) = N3.frac (723871331152224510963560669145139031812354113204000871197430989845756102300193608210907614725942822059906574444582229516492652515459671682333712659278270220788456044350089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1160351338255293034159324073341981973014757976159031819777400672603135642108266147025666274783135616685937906169721983792960206215223639623324473443781323737 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (144774266230772316790058705479161266238664297374936052193587077707775069321970905535186365942287649404915725989832293868791920319824915107086167772099830880435675055367243 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G020082P00AtanSeries.hi) = N3.frac (144774266230772316790058705479161266238664297374936052193587077707775069321970905535186365942287649404915725989832293868791920319824915107086167772099830880435675055367243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G020082P00AtanShifted.lo = N3.frac (723871331152224510963560669145139031812354113204000871197430989845756102300193608210907614725942822059906574444582229516492652515459671682333712659278270220788456044350089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35eb174ea96cf0d0
  have hBridge21 : q11EdgeS004G020082P00AtanShifted.hi = N3.frac (144774266230772316790058705479161266238664297374936052193587077707775069321970905535186365942287649404915725989832293868791920319824915107086167772099830880435675055367243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ae9001e131fdbfa
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (723871331152224510963560669145139031812354113204000871197430989845756102300193608210907614725942822059906574444582229516492652515459671682333712659278270220788456044350089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (723871331152224510963560669145139031812354113204000871197430989845756102300193608210907614725942822059906574444582229516492652515459671682333712659278270220788456044350089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G020082P00AtanSeries.lo) = q11EdgeS004G020082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (144774266230772316790058705479161266238664297374936052193587077707775069321970905535186365942287649404915725989832293868791920319824915107086167772099830880435675055367243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (144774266230772316790058705479161266238664297374936052193587077707775069321970905535186365942287649404915725989832293868791920319824915107086167772099830880435675055367243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G020082P00AtanSeries.hi) = q11EdgeS004G020082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G020082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fac50daee50ea648 : q11EdgeS004G020082P00AtanPositive.lo = N3.frac (420688941251173409039359473912083813276214433433948873536095108002005622918866537155453427702729131637239469957380916443957816385734950503438826660971823029317374742780853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce4faf945507b04d : q11EdgeS004G020082P00AtanPositive.hi = N3.frac (2103444706257504118192529854271821333446044919862249880730496457316673350935382451658056145177549809061801833349883501781073272875530937095304088566206305939920590768977271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P00AtanPositive_exact : atanP q11EdgeS004G020082P00AtanMagnitude = q11EdgeS004G020082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G020082P00AtanMagnitude q11EdgeS004G020082P00AtanReduced q11EdgeS004G020082P00AtanShifted q11EdgeS004G020082P00AtanPositive
    q11EdgeS004G020082P00AtanReduced_exact q11EdgeS004G020082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P00AtanMagnitude = N3.frac (3492928101344855444013) (1485718485850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1485718485850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485718485849999999999 rfl
  have hInt7 : (1 : Int) * 1485718485850000000000 < (3492928101344855444013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2007209615494855444012 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G020082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G020082P00AtanShifted.lo = N3.frac (723871331152224510963560669145139031812354113204000871197430989845756102300193608210907614725942822059906574444582229516492652515459671682333712659278270220788456044350089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35eb174ea96cf0d0
  have hBridge24 : q11EdgeS004G020082P00AtanShifted.hi = N3.frac (144774266230772316790058705479161266238664297374936052193587077707775069321970905535186365942287649404915725989832293868791920319824915107086167772099830880435675055367243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ae9001e131fdbfa
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (144774266230772316790058705479161266238664297374936052193587077707775069321970905535186365942287649404915725989832293868791920319824915107086167772099830880435675055367243 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (420688941251173409039359473912083813276214433433948873536095108002005622918866537155453427702729131637239469957380916443957816385734950503438826660971823029317374742780853 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P00AtanShifted.hi) = N3.frac (420688941251173409039359473912083813276214433433948873536095108002005622918866537155453427702729131637239469957380916443957816385734950503438826660971823029317374742780853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (723871331152224510963560669145139031812354113204000871197430989845756102300193608210907614725942822059906574444582229516492652515459671682333712659278270220788456044350089 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2103444706257504118192529854271821333446044919862249880730496457316673350935382451658056145177549809061801833349883501781073272875530937095304088566206305939920590768977271 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P00AtanShifted.lo) = N3.frac (2103444706257504118192529854271821333446044919862249880730496457316673350935382451658056145177549809061801833349883501781073272875530937095304088566206305939920590768977271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G020082P00AtanPositive.lo = N3.frac (420688941251173409039359473912083813276214433433948873536095108002005622918866537155453427702729131637239469957380916443957816385734950503438826660971823029317374742780853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fac50daee50ea648
  have hBridge46 : q11EdgeS004G020082P00AtanPositive.hi = N3.frac (2103444706257504118192529854271821333446044919862249880730496457316673350935382451658056145177549809061801833349883501781073272875530937095304088566206305939920590768977271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce4faf945507b04d
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (420688941251173409039359473912083813276214433433948873536095108002005622918866537155453427702729131637239469957380916443957816385734950503438826660971823029317374742780853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (420688941251173409039359473912083813276214433433948873536095108002005622918866537155453427702729131637239469957380916443957816385734950503438826660971823029317374742780853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P00AtanShifted.hi) = q11EdgeS004G020082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2103444706257504118192529854271821333446044919862249880730496457316673350935382451658056145177549809061801833349883501781073272875530937095304088566206305939920590768977271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2103444706257504118192529854271821333446044919862249880730496457316673350935382451658056145177549809061801833349883501781073272875530937095304088566206305939920590768977271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P00AtanShifted.lo) = q11EdgeS004G020082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G020082P00AtanValue_exact : atanI q11EdgeS004G020082P00AtanArgument = q11EdgeS004G020082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G020082P00AtanArgument q11EdgeS004G020082P00AtanMagnitude q11EdgeS004G020082P00AtanPositive q11EdgeS004G020082P00AtanValue
    q11EdgeS004G020082P00AtanMagnitude_exact q11EdgeS004G020082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P00AtanArgument = N3.frac (3492928101344855444013) (1485718485850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1485718485850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485718485849999999999 rfl
  have hInt7 : (0 : Int) * 1485718485850000000000 ≤ (3492928101344855444013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3492928101344855444013 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G020082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P00AtanPositive.lo = N3.frac (420688941251173409039359473912083813276214433433948873536095108002005622918866537155453427702729131637239469957380916443957816385734950503438826660971823029317374742780853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fac50daee50ea648
  have hBridge10 : q11EdgeS004G020082P00AtanPositive.hi = N3.frac (2103444706257504118192529854271821333446044919862249880730496457316673350935382451658056145177549809061801833349883501781073272875530937095304088566206305939920590768977271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce4faf945507b04d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1284921059225 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (420688941251173409039359473912083813276214433433948873536095108002005622918866537155453427702729131637239469957380916443957816385734950503438826660971823029317374742780853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 163207101779739480585611527799937497136879599590861914222091052931572250369044320785374084987490855165222066262293468103756369892985612941336861516230073553964986875772928 rfl
  have hInt13 : (420688941251173409039359473912083813276214433433948873536095108002005622918866537155453427702729131637239469957380916443957816385734950503438826660971823029317374742780853 : Int) * 1099511627776 < ((1284921059225 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 196777956649659226774603633073107434043781144950177767033462803699019416767304715651923037348496334187467608265357760896756792512066651536415051387245126446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G020082P00AtanPositive.lo) = N3.frac (1284921059225) 1099511627776 := root129_rdn_cert (1284921059225 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1284921059227 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2103444706257504118192529854271821333446044919862249880730496457316673350935382451658056145177549809061801833349883501781073272875530937095304088566206305939920590768977271 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 816091011077660832601922082779328095805317724731620463510879532608761288373503505975749085736499739357450017074559772429262252690051469232309986926970416577758799956279295 rfl
  have hInt17 : (2103444706257504118192529854271821333446044919862249880730496457316673350935382451658056145177549809061801833349883501781073272875530937095304088566206305939920590768977271 : Int) * 1099511627776 ≤ (1284921059227 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 983834281069332704199153721585896560097985997973577942766889750544197047308241676210736525943436207405998355563696372573303559335209853156449577590405583422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G020082P00AtanPositive.hi) = N3.frac (1284921059227) 1099511627776 := root129_rup_cert (1284921059227 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G020082P00AtanValue.lo = N3.frac (1284921059225) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G020082P00AtanValue.hi = N3.frac (1284921059227) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284921059225 : Int) * 1099511627776 = (1284921059225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G020082P00AtanPositive.lo) = q11EdgeS004G020082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1284921059227 : Int) * 1099511627776 = (1284921059227 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G020082P00AtanPositive.hi) = q11EdgeS004G020082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G020082P00 : EV := ⟨⟨((358286420965 : Rat) / 1099511627776), ((179143210485 : Rat) / 549755813888)⟩, ⟨((1499667058497 : Rat) / 2199023255552), ((1499667058499 : Rat) / 2199023255552)⟩, ⟨((1284921059225 : Rat) / 1099511627776), ((1284921059227 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G020082P00AtU_exact : edge q11EdgeS004G020082P00U q11EdgeS004G020082Y = q11EdgeS004G020082P00 := by
  refine q11Edge082_exact q11EdgeS004G020082P00U q11EdgeS004G020082Y q11EdgeS004G020082P00LogArgument q11EdgeS004G020082P00AtanArgument q11EdgeS004G020082P00LogValue q11EdgeS004G020082P00AtanValue q11EdgeS004G020082P00
    q11EdgeS004G020082P00LogArgument_exact q11EdgeS004G020082P00AtanArgument_exact q11EdgeS004G020082P00LogValue_exact q11EdgeS004G020082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P00U = N3.frac (10478784304034566332039) (5757660409708729805000) := rfl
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
  have hInt18 : (0 : Int) * 5757660409708729805000 ≤ (10478784304034566332039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10478784304034566332039 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G020082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1151532081941745961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151532081941745960 rfl
  have hInt22 : (0 : Int) * 1151532081941745961 ≤ (891431091510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891431091510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G020082P00LogValue.lo = N3.frac (1499667058497) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G020082P00LogValue.hi = N3.frac (1499667058499) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1499667058497 : Int) * (2199023255552 : Int) = (1499667058497 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P00LogValue.lo) = N3.frac (1499667058497) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1499667058499 : Int) * (2199023255552 : Int) = (1499667058499 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P00LogValue.hi) = N3.frac (1499667058499) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G020082P00AtanValue.lo = N3.frac (1284921059225) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G020082P00AtanValue.hi = N3.frac (1284921059227) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1499667058497 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-699356197055 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P00LogValue.lo) - (1 : Rat)) = N3.frac (-699356197055) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2532245827704110632773166825472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10478784304034566332039 : Int) * (-699356197055 : Int) * (2532245827704110632773166825472000 : Int) = (-1465680548125847840648187088789029 : Int) * 5757660409708729805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1465680548125847840648187088789029) (2532245827704110632773166825472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (891431091510000000 : Int) * (1284921059225 : Int) * (9891585264469182159270182912 : Int) = (8948582674446305505310546875 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G020082Y * q11EdgeS004G020082P00AtanValue.lo) = N3.frac (8948582674446305505310546875) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2532245827704110632773166825472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2532245827704110632773166825472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1465680548125847840648187088789029 : Int) * 9891585264469182159270182912 + (8948582674446305505310546875 : Int) * 2532245827704110632773166825472000) * (2532245827704110632773166825472000 : Int) = (825156616532406368711312911210971 : Int) * 2532245827704110632773166825472000 * 9891585264469182159270182912 := rfl
  have hBridge57 : ((q11EdgeS004G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P00AtanValue.lo)) = N3.frac (825156616532406368711312911210971) (2532245827704110632773166825472000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1499667058499 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-699356197053 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P00LogValue.hi) - (1 : Rat)) = N3.frac (-699356197053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10478784304034566332039 : Int) * (-699356197053 : Int) * (12661229138520553163865834127360000 : Int) = (-7328402740608281634632866311281067 : Int) * 5757660409708729805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P00LogValue.hi) - (1 : Rat))) = N3.frac (-7328402740608281634632866311281067) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (891431091510000000 : Int) * (1284921059227 : Int) * (9891585264469182159270182912 : Int) = (8948582674460234116115390625 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G020082Y * q11EdgeS004G020082P00AtanValue.hi) = N3.frac (8948582674460234116115390625) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7328402740608281634632866311281067 : Int) * 9891585264469182159270182912 + (8948582674460234116115390625 : Int) * 12661229138520553163865834127360000) * (12661229138520553163865834127360000 : Int) = (4125783082700818033994833688718933 : Int) * 12661229138520553163865834127360000 * 9891585264469182159270182912 := rfl
  have hBridge77 : ((q11EdgeS004G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P00AtanValue.hi)) = N3.frac (4125783082700818033994833688718933) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2532245827704110632773166825472000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (358286420965 : Int) * 2532245827704110632773166825472000 ≤ (825156616532406368711312911210971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2022917481385519844426406739050496 rfl
  have hInt80 : (825156616532406368711312911210971 : Int) * 1099511627776 < ((358286420965 : Int)+1) * 2532245827704110632773166825472000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509328346318590788346760086421503 rfl
  have hBridge81 : (rdn ((q11EdgeS004G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P00AtanValue.lo))) = N3.frac (358286420965) 1099511627776 := root129_rdn_cert (358286420965 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12661229138520553163865834127360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((358286420970 : Int)-1) * 12661229138520553163865834127360000 < (4125783082700818033994833688718933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2115538236856607466124790368043007 rfl
  have hInt84 : (4125783082700818033994833688718933 : Int) * 1099511627776 ≤ (358286420970 : Int) * 12661229138520553163865834127360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10545690901663945697741043759316992 rfl
  have hBridge85 : (rup ((q11EdgeS004G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P00AtanValue.hi))) = N3.frac (358286420970) 1099511627776 := root129_rup_cert (358286420970 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G020082P00.g.lo = N3.frac (358286420965) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (358286420965 : Int) * 1099511627776 = (358286420965 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P00AtanValue.lo))) = q11EdgeS004G020082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G020082P00.g.hi = N3.frac (179143210485) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (358286420970 : Int) * 549755813888 = (179143210485 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P00AtanValue.hi))) = q11EdgeS004G020082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G020082P00.l.lo = N3.frac (1499667058497) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1499667058497 : Int) * 2199023255552 = (1499667058497 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P00LogValue.lo) = q11EdgeS004G020082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G020082P00.l.hi = N3.frac (1499667058499) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1499667058499 : Int) * 2199023255552 = (1499667058499 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P00LogValue.hi) = q11EdgeS004G020082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G020082P00.a.lo = N3.frac (1284921059225) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1284921059225 : Int) * 1099511627776 = (1284921059225 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G020082P00AtanValue.lo = q11EdgeS004G020082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G020082P00.a.hi = N3.frac (1284921059227) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1284921059227 : Int) * 1099511627776 = (1284921059227 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G020082P00AtanValue.hi = q11EdgeS004G020082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G020082P00_exact : edge (q11EdgeS004G020082X - pinnedEdge 0) q11EdgeS004G020082Y = q11EdgeS004G020082P00 := by
  rw [q11EdgeS004G020082P00U_exact]
  exact q11EdgeS004G020082P00AtU_exact

end Li2Lean.P0.Q11Data
end
