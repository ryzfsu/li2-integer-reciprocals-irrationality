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
def q11EdgeS004G020082P08U : Rat := ((4721123894325836527039 : Rat) / 5757660409708729805000)
def q11EdgeS004G020082P08LogArgument : Rat := ((42155245598342102314792269382084836978107521 : Rat) / 33150653393527298359355878426495338025000000)
def q11EdgeS004G020082P08AtanArgument : Rat := ((4721123894325836527039 : Rat) / 4457155457550000000000)
theorem q11EdgeS004G020082P08U_exact : q11EdgeS004G020082X - pinnedEdge 8 = q11EdgeS004G020082P08U := by
  have hBridge1 : q11EdgeS004G020082X = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11918199406461748783289 : Int) * 32 - (40 : Int) * 5757660409708729805000) * (5757660409708729805000 : Int) = (4721123894325836527039 : Int) * 5757660409708729805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G020082X - pinnedEdge 8) = N3.frac (4721123894325836527039) (5757660409708729805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G020082P08U = N3.frac (4721123894325836527039) (5757660409708729805000) := rfl
  have hInt9 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4721123894325836527039 : Int) * 5757660409708729805000 = (4721123894325836527039 : Int) * 5757660409708729805000 := rfl
  have hBridge12 : (q11EdgeS004G020082X - pinnedEdge 8) = q11EdgeS004G020082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G020082P08LogArgument_exact : q11EdgeS004G020082P08U ^ 2 + q11EdgeS004G020082Y ^ 2 = q11EdgeS004G020082P08LogArgument := by
  have hBridge1 : q11EdgeS004G020082P08U = N3.frac (4721123894325836527039) (5757660409708729805000) := rfl
  have hInt2 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4721123894325836527039 : Int) * (4721123894325836527039 : Int) * (33150653393527298359355878426495338025000000 : Int) = (22289010825574352462789769382084836978107521 : Int) * 5757660409708729805000 * 5757660409708729805000 := rfl
  have hBridge6 : (q11EdgeS004G020082P08U * q11EdgeS004G020082P08U) = N3.frac (22289010825574352462789769382084836978107521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P08U ^ 2) = (q11EdgeS004G020082P08U * q11EdgeS004G020082P08U) := pow_two q11EdgeS004G020082P08U
  have hBridge8 : (q11EdgeS004G020082P08U ^ 2) = N3.frac (22289010825574352462789769382084836978107521) (33150653393527298359355878426495338025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((22289010825574352462789769382084836978107521 : Int) * 1326026135741091934374235137059813521 + (794649390910709994080100000000000000 : Int) * 33150653393527298359355878426495338025000000) * (33150653393527298359355878426495338025000000 : Int) = (42155245598342102314792269382084836978107521 : Int) * 33150653393527298359355878426495338025000000 * 1326026135741091934374235137059813521 := rfl
  have hBridge21 : ((q11EdgeS004G020082P08U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = N3.frac (42155245598342102314792269382084836978107521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G020082P08LogArgument = N3.frac (42155245598342102314792269382084836978107521) (33150653393527298359355878426495338025000000) := rfl
  have hInt23 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42155245598342102314792269382084836978107521 : Int) * 33150653393527298359355878426495338025000000 = (42155245598342102314792269382084836978107521 : Int) * 33150653393527298359355878426495338025000000 := rfl
  have hBridge26 : ((q11EdgeS004G020082P08U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = q11EdgeS004G020082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G020082P08AtanArgument_exact : q11EdgeS004G020082P08U / q11EdgeS004G020082Y = q11EdgeS004G020082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G020082P08U = N3.frac (4721123894325836527039) (5757660409708729805000) := rfl
  have hBridge2 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891431091510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4721123894325836527039 : Int) * 1151532081941745961 * (4457155457550000000000 : Int) = (4721123894325836527039 : Int) * 5757660409708729805000 * (891431091510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G020082P08U / q11EdgeS004G020082Y) = N3.frac (4721123894325836527039) (4457155457550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G020082P08AtanArgument = N3.frac (4721123894325836527039) (4457155457550000000000) := rfl
  have hInt10 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4721123894325836527039 : Int) * 4457155457550000000000 = (4721123894325836527039 : Int) * 4457155457550000000000 := rfl
  have hBridge13 : (q11EdgeS004G020082P08U / q11EdgeS004G020082Y) = q11EdgeS004G020082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G020082P08LogK : Int := 0
def q11EdgeS004G020082P08LogDown : Rat := ((349541999647 : Rat) / 274877906944)
def q11EdgeS004G020082P08LogUp : Rat := ((1398167998589 : Rat) / 1099511627776)
def q11EdgeS004G020082P08LogY : Rat := ((74664092703 : Rat) / 624419906591)
theorem q11EdgeS004G020082P08LogK_exact : logRed q11EdgeS004G020082P08LogArgument = q11EdgeS004G020082P08LogK := by
  have hBridge1 : q11EdgeS004G020082P08LogArgument = N3.frac (42155245598342102314792269382084836978107521) (33150653393527298359355878426495338025000000) := rfl
  have hInt2 : (33150653393527298359355878426495338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3544649814831476826369092142941443680605119 : Int) * 42155245598342102314792269382084836978107521 + (4507470236876666554656888483844900948882829 : Int) * 33150653393527298359355878426495338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G020082P08LogArgument.num = (42155245598342102314792269382084836978107521 : Int) ∧ q11EdgeS004G020082P08LogArgument.den = (33150653393527298359355878426495338025000000 : Nat) := N3.canonical hInt2 (-3544649814831476826369092142941443680605119) (4507470236876666554656888483844900948882829) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 42155245598342102314792269382084836978107521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (42155245598342102314792269382084836978107521 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 42155245598342102314792269382084836978107521 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33150653393527298359355878426495338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33150653393527298359355878426495338025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33150653393527298359355878426495338025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42155245598342102314792269382084836978107521 : Int) * 1 * (33150653393527298359355878426495338025000000 : Int) = (42155245598342102314792269382084836978107521 : Int) * 33150653393527298359355878426495338025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G020082P08LogArgument / pow2z (0 : Int)) = N3.frac (42155245598342102314792269382084836978107521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (33150653393527298359355878426495338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33150653393527298359355878426495338024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (42155245598342102314792269382084836978107521 : Int) * 3 ≤ (4 : Int) * 33150653393527298359355878426495338025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6136876779082886493046705559726841165677437 rfl
  have hBridge42 : (q11EdgeS004G020082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (33150653393527298359355878426495338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33150653393527298359355878426495338024999999 rfl
  have hInt45 : (2 : Int) * 33150653393527298359355878426495338025000000 ≤ (42155245598342102314792269382084836978107521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60164430007971710225665051293263834884322563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G020082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G020082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G020082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 42155245598342102314792269382084836978107521 : Int) - (Nat.log2 33150653393527298359355878426495338025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G020082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G020082P08LogDown_exact : rdn (q11EdgeS004G020082P08LogArgument / pow2z q11EdgeS004G020082P08LogK) = q11EdgeS004G020082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G020082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P08LogArgument = N3.frac (42155245598342102314792269382084836978107521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42155245598342102314792269382084836978107521 : Int) * 1 * (33150653393527298359355878426495338025000000 : Int) = (42155245598342102314792269382084836978107521 : Int) * 33150653393527298359355878426495338025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P08LogArgument / pow2z q11EdgeS004G020082P08LogK) = N3.frac (42155245598342102314792269382084836978107521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33150653393527298359355878426495338025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1398167998588 : Int) * 33150653393527298359355878426495338025000000 ≤ (42155245598342102314792269382084836978107521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17630902207841127191551360799814581958103296 rfl
  have hInt18 : (42155245598342102314792269382084836978107521 : Int) * 1099511627776 < ((1398167998588 : Int)+1) * 33150653393527298359355878426495338025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15519751185686171167804517626680756066896703 rfl
  have hBridge19 : (rdn (q11EdgeS004G020082P08LogArgument / pow2z q11EdgeS004G020082P08LogK)) = N3.frac (1398167998588) 1099511627776 := root129_rdn_cert (1398167998588 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P08LogDown = N3.frac (349541999647) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1398167998588 : Int) * 274877906944 = (349541999647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G020082P08LogArgument / pow2z q11EdgeS004G020082P08LogK)) = q11EdgeS004G020082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P08LogUp_exact : rup (q11EdgeS004G020082P08LogArgument / pow2z q11EdgeS004G020082P08LogK) = q11EdgeS004G020082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G020082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P08LogArgument = N3.frac (42155245598342102314792269382084836978107521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42155245598342102314792269382084836978107521 : Int) * 1 * (33150653393527298359355878426495338025000000 : Int) = (42155245598342102314792269382084836978107521 : Int) * 33150653393527298359355878426495338025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P08LogArgument / pow2z q11EdgeS004G020082P08LogK) = N3.frac (42155245598342102314792269382084836978107521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33150653393527298359355878426495338025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1398167998589 : Int)-1) * 33150653393527298359355878426495338025000000 < (42155245598342102314792269382084836978107521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17630902207841127191551360799814581958103295 rfl
  have hInt18 : (42155245598342102314792269382084836978107521 : Int) * 1099511627776 ≤ (1398167998589 : Int) * 33150653393527298359355878426495338025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15519751185686171167804517626680756066896704 rfl
  have hBridge19 : (rup (q11EdgeS004G020082P08LogArgument / pow2z q11EdgeS004G020082P08LogK)) = N3.frac (1398167998589) 1099511627776 := root129_rup_cert (1398167998589 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P08LogUp = N3.frac (1398167998589) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1398167998589 : Int) * 1099511627776 = (1398167998589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G020082P08LogArgument / pow2z q11EdgeS004G020082P08LogK)) = q11EdgeS004G020082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P08LogY_exact : logCoordinate q11EdgeS004G020082P08LogDown = q11EdgeS004G020082P08LogY := by
  have hBridge1 : q11EdgeS004G020082P08LogDown = N3.frac (349541999647) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((349541999647 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (74664092703 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G020082P08LogDown - (1 : Rat)) = N3.frac (74664092703) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((349541999647 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (624419906591 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G020082P08LogDown + (1 : Rat)) = N3.frac (624419906591) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74664092703 : Int) * 274877906944 * (624419906591 : Int) = (74664092703 : Int) * 274877906944 * (624419906591 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G020082P08LogDown - (1 : Rat)) / (q11EdgeS004G020082P08LogDown + (1 : Rat))) = N3.frac (74664092703) (624419906591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G020082P08LogDown = ((q11EdgeS004G020082P08LogDown - (1 : Rat)) / (q11EdgeS004G020082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G020082P08LogDown = N3.frac (74664092703) (624419906591) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G020082P08LogY = N3.frac (74664092703) (624419906591) := rfl
  have hInt23 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74664092703 : Int) * 624419906591 = (74664092703 : Int) * 624419906591 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G020082P08LogDown = q11EdgeS004G020082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G020082P08LogH0 : Rat := ((3485867615310242686801630738983049539770458147441818919848203900012701822764102168033245330547355643172966934906941329932 : Rat) / 3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385)
def q11EdgeS004G020082P08LogH1 : Rat := ((8974754735688893707321407214965133835500708775086429321011662452978337082345886929057582907743649 : Rat) / 26692908886993051811077779003472597642335863689553615313227303948728060475246839994511962279866755)
def q11EdgeS004G020082P08LogH2 : Rat := ((4611194032931390234532558035928962576603052363589930771690612477300776032 : Rat) / 22820290538526245628317004543134279666713657376920590873570885109261550785)
def q11EdgeS004G020082P08LogH3 : Rat := ((1691057783873551342626239583736164346312190747575 : Rat) / 11705707964631229398764944349160120910394882113997)
def q11EdgeS004G020082P08LogH4 : Rat := ((4339074957870704418269972 : Rat) / 38600121754964203358886819)
def q11EdgeS004G020082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P08LogP1 : Rat := ((5574726739162177846209 : Rat) / 389900219747113165241281)
def q11EdgeS004G020082P08LogP2 : Rat := ((31077578216329768472495785818702990055671681 : Rat) / 152022181358847135048895381157923648186946520961)
def q11EdgeS004G020082P08LogP3 : Rat := ((173249006270977581445817540992101563361510235352875437229414507329 : Rat) / 59273481918249988644979232579569557575879629550443093178106195088991041)
def q11EdgeS004G020082P08LogP4 : Rat := ((965815867792094553650426004267703742104405433070409276478171158826413389151716065365761 : Rat) / 23110743625102209360240501301707876746611137393552913691105890864699619459088173155421612363521)
def q11EdgeS004G020082P08LogP5 : Rat := ((5384159543287712338324298091640001453307251132587067525602381387237586383313413460883285138800701978792250049 : Rat) / 9010884017946546147771489766435878482882470073753298327896534984524276038689180175709349640793276740525586906647710401)
def q11EdgeS004G020082P08LogP6 : Rat := ((30015218173881229340972713314716378256424657215708159449179409106978727335583170797565935513539559567682482738352171719007794714241 : Rat) / 3513345658713108353579826221903883887180735598254492906067168204616434456975725571639271604513302347058538197020672443737362411117395378263681)
theorem q11EdgeS004G020082P08LogH6_exact : hsum (q11EdgeS004G020082P08LogY ^ 2) 6 0 = q11EdgeS004G020082P08LogH6 := by
  have hBridge1 : q11EdgeS004G020082P08LogY = N3.frac (74664092703) (624419906591) := rfl
  have hInt2 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74664092703 : Int) * (74664092703 : Int) * (389900219747113165241281 : Int) = (5574726739162177846209 : Int) * 624419906591 * 624419906591 := rfl
  have hBridge6 : (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) = N3.frac (5574726739162177846209) (389900219747113165241281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P08LogY ^ 2) = (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) := pow_two q11EdgeS004G020082P08LogY
  have hBridge8 : (q11EdgeS004G020082P08LogY ^ 2) = N3.frac (5574726739162177846209) (389900219747113165241281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G020082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G020082P08LogH5_exact : hsum (q11EdgeS004G020082P08LogY ^ 2) 5 1 = q11EdgeS004G020082P08LogH5 := by
  have hBridge1 : q11EdgeS004G020082P08LogY = N3.frac (74664092703) (624419906591) := rfl
  have hInt2 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74664092703 : Int) * (74664092703 : Int) * (389900219747113165241281 : Int) = (5574726739162177846209 : Int) * 624419906591 * 624419906591 := rfl
  have hBridge6 : (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) = N3.frac (5574726739162177846209) (389900219747113165241281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P08LogY ^ 2) = (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) := pow_two q11EdgeS004G020082P08LogY
  have hBridge8 : (q11EdgeS004G020082P08LogY ^ 2) = N3.frac (5574726739162177846209) (389900219747113165241281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5574726739162177846209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 389900219747113165241281 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH6)) = q11EdgeS004G020082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P08LogY ^ 2) 5 0 q11EdgeS004G020082P08LogH6 q11EdgeS004G020082P08LogH5 q11EdgeS004G020082P08LogH6_exact hBridge32
theorem q11EdgeS004G020082P08LogH4_exact : hsum (q11EdgeS004G020082P08LogY ^ 2) 4 2 = q11EdgeS004G020082P08LogH4 := by
  have hBridge1 : q11EdgeS004G020082P08LogY = N3.frac (74664092703) (624419906591) := rfl
  have hInt2 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74664092703 : Int) * (74664092703 : Int) * (389900219747113165241281 : Int) = (5574726739162177846209 : Int) * 624419906591 * 624419906591 := rfl
  have hBridge6 : (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) = N3.frac (5574726739162177846209) (389900219747113165241281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P08LogY ^ 2) = (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) := pow_two q11EdgeS004G020082P08LogY
  have hBridge8 : (q11EdgeS004G020082P08LogY ^ 2) = N3.frac (5574726739162177846209) (389900219747113165241281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P08LogH4 = N3.frac (4339074957870704418269972) (38600121754964203358886819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4288902417218244817654091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5574726739162177846209 : Int) * (1 : Int) * (4288902417218244817654091 : Int) = (5574726739162177846209 : Int) * 389900219747113165241281 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH5) = N3.frac (5574726739162177846209) (4288902417218244817654091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4288902417218244817654091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38600121754964203358886819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4288902417218244817654091 + (5574726739162177846209 : Int) * 9) * (38600121754964203358886819 : Int) = (4339074957870704418269972 : Int) * 9 * 4288902417218244817654091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH5)) = N3.frac (4339074957870704418269972) (38600121754964203358886819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38600121754964203358886819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38600121754964203358886819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4339074957870704418269972 : Int) * 38600121754964203358886819 = (4339074957870704418269972 : Int) * 38600121754964203358886819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH5)) = q11EdgeS004G020082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P08LogY ^ 2) 4 1 q11EdgeS004G020082P08LogH5 q11EdgeS004G020082P08LogH4 q11EdgeS004G020082P08LogH5_exact hBridge32
theorem q11EdgeS004G020082P08LogH3_exact : hsum (q11EdgeS004G020082P08LogY ^ 2) 3 3 = q11EdgeS004G020082P08LogH3 := by
  have hBridge1 : q11EdgeS004G020082P08LogY = N3.frac (74664092703) (624419906591) := rfl
  have hInt2 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74664092703 : Int) * (74664092703 : Int) * (389900219747113165241281 : Int) = (5574726739162177846209 : Int) * 624419906591 * 624419906591 := rfl
  have hBridge6 : (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) = N3.frac (5574726739162177846209) (389900219747113165241281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P08LogY ^ 2) = (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) := pow_two q11EdgeS004G020082P08LogY
  have hBridge8 : (q11EdgeS004G020082P08LogY ^ 2) = N3.frac (5574726739162177846209) (389900219747113165241281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P08LogH3 = N3.frac (1691057783873551342626239583736164346312190747575) (11705707964631229398764944349160120910394882113997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P08LogH4 = N3.frac (4339074957870704418269972) (38600121754964203358886819) := rfl
  have hInt19 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38600121754964203358886819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1672243994947318485537849192737160130056411730571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5574726739162177846209 : Int) * (4339074957870704418269972 : Int) * (1672243994947318485537849192737160130056411730571 : Int) = (2687684132318979584055770142714888036539859572 : Int) * 389900219747113165241281 * 38600121754964203358886819 := rfl
  have hBridge23 : ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH4) = N3.frac (2687684132318979584055770142714888036539859572) (1672243994947318485537849192737160130056411730571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1672243994947318485537849192737160130056411730571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11705707964631229398764944349160120910394882113997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1672243994947318485537849192737160130056411730571 + (2687684132318979584055770142714888036539859572 : Int) * 7) * (11705707964631229398764944349160120910394882113997 : Int) = (1691057783873551342626239583736164346312190747575 : Int) * 7 * 1672243994947318485537849192737160130056411730571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH4)) = N3.frac (1691057783873551342626239583736164346312190747575) (11705707964631229398764944349160120910394882113997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11705707964631229398764944349160120910394882113997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11705707964631229398764944349160120910394882113997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1691057783873551342626239583736164346312190747575 : Int) * 11705707964631229398764944349160120910394882113997 = (1691057783873551342626239583736164346312190747575 : Int) * 11705707964631229398764944349160120910394882113997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH4)) = q11EdgeS004G020082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P08LogY ^ 2) 3 2 q11EdgeS004G020082P08LogH4 q11EdgeS004G020082P08LogH3 q11EdgeS004G020082P08LogH4_exact hBridge32
theorem q11EdgeS004G020082P08LogH2_exact : hsum (q11EdgeS004G020082P08LogY ^ 2) 2 4 = q11EdgeS004G020082P08LogH2 := by
  have hBridge1 : q11EdgeS004G020082P08LogY = N3.frac (74664092703) (624419906591) := rfl
  have hInt2 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74664092703 : Int) * (74664092703 : Int) * (389900219747113165241281 : Int) = (5574726739162177846209 : Int) * 624419906591 * 624419906591 := rfl
  have hBridge6 : (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) = N3.frac (5574726739162177846209) (389900219747113165241281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P08LogY ^ 2) = (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) := pow_two q11EdgeS004G020082P08LogY
  have hBridge8 : (q11EdgeS004G020082P08LogY ^ 2) = N3.frac (5574726739162177846209) (389900219747113165241281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P08LogH2 = N3.frac (4611194032931390234532558035928962576603052363589930771690612477300776032) (22820290538526245628317004543134279666713657376920590873570885109261550785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P08LogH3 = N3.frac (1691057783873551342626239583736164346312190747575) (11705707964631229398764944349160120910394882113997) := rfl
  have hInt19 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11705707964631229398764944349160120910394882113997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4564058107705249125663400908626855933342731475384118174714177021852310157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5574726739162177846209 : Int) * (1691057783873551342626239583736164346312190747575 : Int) * (4564058107705249125663400908626855933342731475384118174714177021852310157 : Int) = (9427185045228221773831425460421328652064177641162519395287091089693175 : Int) * 389900219747113165241281 * 11705707964631229398764944349160120910394882113997 := rfl
  have hBridge23 : ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH3) = N3.frac (9427185045228221773831425460421328652064177641162519395287091089693175) (4564058107705249125663400908626855933342731475384118174714177021852310157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4564058107705249125663400908626855933342731475384118174714177021852310157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22820290538526245628317004543134279666713657376920590873570885109261550785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4564058107705249125663400908626855933342731475384118174714177021852310157 + (9427185045228221773831425460421328652064177641162519395287091089693175 : Int) * 5) * (22820290538526245628317004543134279666713657376920590873570885109261550785 : Int) = (4611194032931390234532558035928962576603052363589930771690612477300776032 : Int) * 5 * 4564058107705249125663400908626855933342731475384118174714177021852310157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH3)) = N3.frac (4611194032931390234532558035928962576603052363589930771690612477300776032) (22820290538526245628317004543134279666713657376920590873570885109261550785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22820290538526245628317004543134279666713657376920590873570885109261550785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22820290538526245628317004543134279666713657376920590873570885109261550785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4611194032931390234532558035928962576603052363589930771690612477300776032 : Int) * 22820290538526245628317004543134279666713657376920590873570885109261550785 = (4611194032931390234532558035928962576603052363589930771690612477300776032 : Int) * 22820290538526245628317004543134279666713657376920590873570885109261550785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH3)) = q11EdgeS004G020082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P08LogY ^ 2) 2 3 q11EdgeS004G020082P08LogH3 q11EdgeS004G020082P08LogH2 q11EdgeS004G020082P08LogH3_exact hBridge32
theorem q11EdgeS004G020082P08LogH1_exact : hsum (q11EdgeS004G020082P08LogY ^ 2) 1 5 = q11EdgeS004G020082P08LogH1 := by
  have hBridge1 : q11EdgeS004G020082P08LogY = N3.frac (74664092703) (624419906591) := rfl
  have hInt2 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74664092703 : Int) * (74664092703 : Int) * (389900219747113165241281 : Int) = (5574726739162177846209 : Int) * 624419906591 * 624419906591 := rfl
  have hBridge6 : (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) = N3.frac (5574726739162177846209) (389900219747113165241281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P08LogY ^ 2) = (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) := pow_two q11EdgeS004G020082P08LogY
  have hBridge8 : (q11EdgeS004G020082P08LogY ^ 2) = N3.frac (5574726739162177846209) (389900219747113165241281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P08LogH1 = N3.frac (8974754735688893707321407214965133835500708775086429321011662452978337082345886929057582907743649) (26692908886993051811077779003472597642335863689553615313227303948728060475246839994511962279866755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P08LogH2 = N3.frac (4611194032931390234532558035928962576603052363589930771690612477300776032) (22820290538526245628317004543134279666713657376920590873570885109261550785) := rfl
  have hInt19 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22820290538526245628317004543134279666713657376920590873570885109261550785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8897636295664350603692593001157532547445287896517871771075767982909353491748946664837320759955585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5574726739162177846209 : Int) * (4611194032931390234532558035928962576603052363589930771690612477300776032 : Int) * (8897636295664350603692593001157532547445287896517871771075767982909353491748946664837320759955585 : Int) = (25706146674847701209604737935867096018473626189519183311964823356327863532313421406754049262688 : Int) * 389900219747113165241281 * 22820290538526245628317004543134279666713657376920590873570885109261550785 := rfl
  have hBridge23 : ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH2) = N3.frac (25706146674847701209604737935867096018473626189519183311964823356327863532313421406754049262688) (8897636295664350603692593001157532547445287896517871771075767982909353491748946664837320759955585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8897636295664350603692593001157532547445287896517871771075767982909353491748946664837320759955585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26692908886993051811077779003472597642335863689553615313227303948728060475246839994511962279866755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8897636295664350603692593001157532547445287896517871771075767982909353491748946664837320759955585 + (25706146674847701209604737935867096018473626189519183311964823356327863532313421406754049262688 : Int) * 3) * (26692908886993051811077779003472597642335863689553615313227303948728060475246839994511962279866755 : Int) = (8974754735688893707321407214965133835500708775086429321011662452978337082345886929057582907743649 : Int) * 3 * 8897636295664350603692593001157532547445287896517871771075767982909353491748946664837320759955585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH2)) = N3.frac (8974754735688893707321407214965133835500708775086429321011662452978337082345886929057582907743649) (26692908886993051811077779003472597642335863689553615313227303948728060475246839994511962279866755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26692908886993051811077779003472597642335863689553615313227303948728060475246839994511962279866755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26692908886993051811077779003472597642335863689553615313227303948728060475246839994511962279866755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8974754735688893707321407214965133835500708775086429321011662452978337082345886929057582907743649 : Int) * 26692908886993051811077779003472597642335863689553615313227303948728060475246839994511962279866755 = (8974754735688893707321407214965133835500708775086429321011662452978337082345886929057582907743649 : Int) * 26692908886993051811077779003472597642335863689553615313227303948728060475246839994511962279866755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH2)) = q11EdgeS004G020082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P08LogY ^ 2) 1 4 q11EdgeS004G020082P08LogH2 q11EdgeS004G020082P08LogH1 q11EdgeS004G020082P08LogH2_exact hBridge32
theorem q11EdgeS004G020082P08LogH0_exact : hsum (q11EdgeS004G020082P08LogY ^ 2) 0 6 = q11EdgeS004G020082P08LogH0 := by
  have hBridge1 : q11EdgeS004G020082P08LogY = N3.frac (74664092703) (624419906591) := rfl
  have hInt2 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74664092703 : Int) * (74664092703 : Int) * (389900219747113165241281 : Int) = (5574726739162177846209 : Int) * 624419906591 * 624419906591 := rfl
  have hBridge6 : (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) = N3.frac (5574726739162177846209) (389900219747113165241281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P08LogY ^ 2) = (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) := pow_two q11EdgeS004G020082P08LogY
  have hBridge8 : (q11EdgeS004G020082P08LogY ^ 2) = N3.frac (5574726739162177846209) (389900219747113165241281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P08LogH0 = N3.frac (3485867615310242686801630738983049539770458147441818919848203900012701822764102168033245330547355643172966934906941329932) (3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P08LogH1 = N3.frac (8974754735688893707321407214965133835500708775086429321011662452978337082345886929057582907743649) (26692908886993051811077779003472597642335863689553615313227303948728060475246839994511962279866755) := rfl
  have hInt19 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26692908886993051811077779003472597642335863689553615313227303948728060475246839994511962279866755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5574726739162177846209 : Int) * (8974754735688893707321407214965133835500708775086429321011662452978337082345886929057582907743649 : Int) * (3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385 : Int) = (16677268400822419909607178905236323860707169046799063608037930970855547868767800385145718841944098070615975847572825547 : Int) * 389900219747113165241281 * 26692908886993051811077779003472597642335863689553615313227303948728060475246839994511962279866755 := rfl
  have hBridge23 : ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH1) = N3.frac (16677268400822419909607178905236323860707169046799063608037930970855547868767800385145718841944098070615975847572825547) (3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385 + (16677268400822419909607178905236323860707169046799063608037930970855547868767800385145718841944098070615975847572825547 : Int) * 1) * (3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385 : Int) = (3485867615310242686801630738983049539770458147441818919848203900012701822764102168033245330547355643172966934906941329932 : Int) * 1 * 3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH1)) = N3.frac (3485867615310242686801630738983049539770458147441818919848203900012701822764102168033245330547355643172966934906941329932) (3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3485867615310242686801630738983049539770458147441818919848203900012701822764102168033245330547355643172966934906941329932 : Int) * 3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385 = (3485867615310242686801630738983049539770458147441818919848203900012701822764102168033245330547355643172966934906941329932 : Int) * 3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P08LogY ^ 2) * q11EdgeS004G020082P08LogH1)) = q11EdgeS004G020082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P08LogY ^ 2) 0 5 q11EdgeS004G020082P08LogH1 q11EdgeS004G020082P08LogH0 q11EdgeS004G020082P08LogH1_exact hBridge32
theorem q11EdgeS004G020082P08LogP0_exact : (q11EdgeS004G020082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P08LogP0 := by
  have hBridge1 : q11EdgeS004G020082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G020082P08LogP1_exact : (q11EdgeS004G020082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P08LogP1 := by
  have hBridge1 : q11EdgeS004G020082P08LogP1 = N3.frac (5574726739162177846209) (389900219747113165241281) := rfl
  have hBridge2 : q11EdgeS004G020082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P08LogY = N3.frac (74664092703) (624419906591) := rfl
  have hInt4 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (74664092703 : Int) * (74664092703 : Int) * (389900219747113165241281 : Int) = (5574726739162177846209 : Int) * 624419906591 * 624419906591 := rfl
  have hBridge8 : (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) = N3.frac (5574726739162177846209) (389900219747113165241281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P08LogY ^ 2) = (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) := pow_two q11EdgeS004G020082P08LogY
  have hBridge10 : (q11EdgeS004G020082P08LogY ^ 2) = N3.frac (5574726739162177846209) (389900219747113165241281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5574726739162177846209 : Int) * (389900219747113165241281 : Int) = (5574726739162177846209 : Int) * 1 * 389900219747113165241281 := rfl
  have hBridge15 : (q11EdgeS004G020082P08LogP0 * (q11EdgeS004G020082P08LogY ^ 2)) = N3.frac (5574726739162177846209) (389900219747113165241281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5574726739162177846209 : Int) * 389900219747113165241281 = (5574726739162177846209 : Int) * 389900219747113165241281 := rfl
  have hBridge19 : (q11EdgeS004G020082P08LogP0 * (q11EdgeS004G020082P08LogY ^ 2)) = q11EdgeS004G020082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P08LogY ^ 2) 0 q11EdgeS004G020082P08LogP0 q11EdgeS004G020082P08LogP1 q11EdgeS004G020082P08LogP0_exact hBridge19
theorem q11EdgeS004G020082P08LogP2_exact : (q11EdgeS004G020082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P08LogP2 := by
  have hBridge1 : q11EdgeS004G020082P08LogP2 = N3.frac (31077578216329768472495785818702990055671681) (152022181358847135048895381157923648186946520961) := rfl
  have hBridge2 : q11EdgeS004G020082P08LogP1 = N3.frac (5574726739162177846209) (389900219747113165241281) := rfl
  have hBridge3 : q11EdgeS004G020082P08LogY = N3.frac (74664092703) (624419906591) := rfl
  have hInt4 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (74664092703 : Int) * (74664092703 : Int) * (389900219747113165241281 : Int) = (5574726739162177846209 : Int) * 624419906591 * 624419906591 := rfl
  have hBridge8 : (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) = N3.frac (5574726739162177846209) (389900219747113165241281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P08LogY ^ 2) = (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) := pow_two q11EdgeS004G020082P08LogY
  have hBridge10 : (q11EdgeS004G020082P08LogY ^ 2) = N3.frac (5574726739162177846209) (389900219747113165241281) := hBridge9.trans hBridge8
  have hInt11 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (152022181358847135048895381157923648186946520961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5574726739162177846209 : Int) * (5574726739162177846209 : Int) * (152022181358847135048895381157923648186946520961 : Int) = (31077578216329768472495785818702990055671681 : Int) * 389900219747113165241281 * 389900219747113165241281 := rfl
  have hBridge15 : (q11EdgeS004G020082P08LogP1 * (q11EdgeS004G020082P08LogY ^ 2)) = N3.frac (31077578216329768472495785818702990055671681) (152022181358847135048895381157923648186946520961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (152022181358847135048895381157923648186946520961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (152022181358847135048895381157923648186946520961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31077578216329768472495785818702990055671681 : Int) * 152022181358847135048895381157923648186946520961 = (31077578216329768472495785818702990055671681 : Int) * 152022181358847135048895381157923648186946520961 := rfl
  have hBridge19 : (q11EdgeS004G020082P08LogP1 * (q11EdgeS004G020082P08LogY ^ 2)) = q11EdgeS004G020082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P08LogY ^ 2) 1 q11EdgeS004G020082P08LogP1 q11EdgeS004G020082P08LogP2 q11EdgeS004G020082P08LogP1_exact hBridge19
theorem q11EdgeS004G020082P08LogP3_exact : (q11EdgeS004G020082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P08LogP3 := by
  have hBridge1 : q11EdgeS004G020082P08LogP3 = N3.frac (173249006270977581445817540992101563361510235352875437229414507329) (59273481918249988644979232579569557575879629550443093178106195088991041) := rfl
  have hBridge2 : q11EdgeS004G020082P08LogP2 = N3.frac (31077578216329768472495785818702990055671681) (152022181358847135048895381157923648186946520961) := rfl
  have hBridge3 : q11EdgeS004G020082P08LogY = N3.frac (74664092703) (624419906591) := rfl
  have hInt4 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (74664092703 : Int) * (74664092703 : Int) * (389900219747113165241281 : Int) = (5574726739162177846209 : Int) * 624419906591 * 624419906591 := rfl
  have hBridge8 : (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) = N3.frac (5574726739162177846209) (389900219747113165241281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P08LogY ^ 2) = (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) := pow_two q11EdgeS004G020082P08LogY
  have hBridge10 : (q11EdgeS004G020082P08LogY ^ 2) = N3.frac (5574726739162177846209) (389900219747113165241281) := hBridge9.trans hBridge8
  have hInt11 : (152022181358847135048895381157923648186946520961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59273481918249988644979232579569557575879629550443093178106195088991041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31077578216329768472495785818702990055671681 : Int) * (5574726739162177846209 : Int) * (59273481918249988644979232579569557575879629550443093178106195088991041 : Int) = (173249006270977581445817540992101563361510235352875437229414507329 : Int) * 152022181358847135048895381157923648186946520961 * 389900219747113165241281 := rfl
  have hBridge15 : (q11EdgeS004G020082P08LogP2 * (q11EdgeS004G020082P08LogY ^ 2)) = N3.frac (173249006270977581445817540992101563361510235352875437229414507329) (59273481918249988644979232579569557575879629550443093178106195088991041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59273481918249988644979232579569557575879629550443093178106195088991041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59273481918249988644979232579569557575879629550443093178106195088991041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (173249006270977581445817540992101563361510235352875437229414507329 : Int) * 59273481918249988644979232579569557575879629550443093178106195088991041 = (173249006270977581445817540992101563361510235352875437229414507329 : Int) * 59273481918249988644979232579569557575879629550443093178106195088991041 := rfl
  have hBridge19 : (q11EdgeS004G020082P08LogP2 * (q11EdgeS004G020082P08LogY ^ 2)) = q11EdgeS004G020082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P08LogY ^ 2) 2 q11EdgeS004G020082P08LogP2 q11EdgeS004G020082P08LogP3 q11EdgeS004G020082P08LogP2_exact hBridge19
theorem q11EdgeS004G020082P08LogP4_exact : (q11EdgeS004G020082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P08LogP4 := by
  have hBridge1 : q11EdgeS004G020082P08LogP4 = N3.frac (965815867792094553650426004267703742104405433070409276478171158826413389151716065365761) (23110743625102209360240501301707876746611137393552913691105890864699619459088173155421612363521) := rfl
  have hBridge2 : q11EdgeS004G020082P08LogP3 = N3.frac (173249006270977581445817540992101563361510235352875437229414507329) (59273481918249988644979232579569557575879629550443093178106195088991041) := rfl
  have hBridge3 : q11EdgeS004G020082P08LogY = N3.frac (74664092703) (624419906591) := rfl
  have hInt4 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (74664092703 : Int) * (74664092703 : Int) * (389900219747113165241281 : Int) = (5574726739162177846209 : Int) * 624419906591 * 624419906591 := rfl
  have hBridge8 : (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) = N3.frac (5574726739162177846209) (389900219747113165241281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P08LogY ^ 2) = (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) := pow_two q11EdgeS004G020082P08LogY
  have hBridge10 : (q11EdgeS004G020082P08LogY ^ 2) = N3.frac (5574726739162177846209) (389900219747113165241281) := hBridge9.trans hBridge8
  have hInt11 : (59273481918249988644979232579569557575879629550443093178106195088991041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23110743625102209360240501301707876746611137393552913691105890864699619459088173155421612363521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (173249006270977581445817540992101563361510235352875437229414507329 : Int) * (5574726739162177846209 : Int) * (23110743625102209360240501301707876746611137393552913691105890864699619459088173155421612363521 : Int) = (965815867792094553650426004267703742104405433070409276478171158826413389151716065365761 : Int) * 59273481918249988644979232579569557575879629550443093178106195088991041 * 389900219747113165241281 := rfl
  have hBridge15 : (q11EdgeS004G020082P08LogP3 * (q11EdgeS004G020082P08LogY ^ 2)) = N3.frac (965815867792094553650426004267703742104405433070409276478171158826413389151716065365761) (23110743625102209360240501301707876746611137393552913691105890864699619459088173155421612363521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23110743625102209360240501301707876746611137393552913691105890864699619459088173155421612363521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23110743625102209360240501301707876746611137393552913691105890864699619459088173155421612363521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (965815867792094553650426004267703742104405433070409276478171158826413389151716065365761 : Int) * 23110743625102209360240501301707876746611137393552913691105890864699619459088173155421612363521 = (965815867792094553650426004267703742104405433070409276478171158826413389151716065365761 : Int) * 23110743625102209360240501301707876746611137393552913691105890864699619459088173155421612363521 := rfl
  have hBridge19 : (q11EdgeS004G020082P08LogP3 * (q11EdgeS004G020082P08LogY ^ 2)) = q11EdgeS004G020082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P08LogY ^ 2) 3 q11EdgeS004G020082P08LogP3 q11EdgeS004G020082P08LogP4 q11EdgeS004G020082P08LogP3_exact hBridge19
theorem q11EdgeS004G020082P08LogP5_exact : (q11EdgeS004G020082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P08LogP5 := by
  have hBridge1 : q11EdgeS004G020082P08LogP5 = N3.frac (5384159543287712338324298091640001453307251132587067525602381387237586383313413460883285138800701978792250049) (9010884017946546147771489766435878482882470073753298327896534984524276038689180175709349640793276740525586906647710401) := rfl
  have hBridge2 : q11EdgeS004G020082P08LogP4 = N3.frac (965815867792094553650426004267703742104405433070409276478171158826413389151716065365761) (23110743625102209360240501301707876746611137393552913691105890864699619459088173155421612363521) := rfl
  have hBridge3 : q11EdgeS004G020082P08LogY = N3.frac (74664092703) (624419906591) := rfl
  have hInt4 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (74664092703 : Int) * (74664092703 : Int) * (389900219747113165241281 : Int) = (5574726739162177846209 : Int) * 624419906591 * 624419906591 := rfl
  have hBridge8 : (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) = N3.frac (5574726739162177846209) (389900219747113165241281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P08LogY ^ 2) = (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) := pow_two q11EdgeS004G020082P08LogY
  have hBridge10 : (q11EdgeS004G020082P08LogY ^ 2) = N3.frac (5574726739162177846209) (389900219747113165241281) := hBridge9.trans hBridge8
  have hInt11 : (23110743625102209360240501301707876746611137393552913691105890864699619459088173155421612363521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9010884017946546147771489766435878482882470073753298327896534984524276038689180175709349640793276740525586906647710401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (965815867792094553650426004267703742104405433070409276478171158826413389151716065365761 : Int) * (5574726739162177846209 : Int) * (9010884017946546147771489766435878482882470073753298327896534984524276038689180175709349640793276740525586906647710401 : Int) = (5384159543287712338324298091640001453307251132587067525602381387237586383313413460883285138800701978792250049 : Int) * 23110743625102209360240501301707876746611137393552913691105890864699619459088173155421612363521 * 389900219747113165241281 := rfl
  have hBridge15 : (q11EdgeS004G020082P08LogP4 * (q11EdgeS004G020082P08LogY ^ 2)) = N3.frac (5384159543287712338324298091640001453307251132587067525602381387237586383313413460883285138800701978792250049) (9010884017946546147771489766435878482882470073753298327896534984524276038689180175709349640793276740525586906647710401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9010884017946546147771489766435878482882470073753298327896534984524276038689180175709349640793276740525586906647710401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9010884017946546147771489766435878482882470073753298327896534984524276038689180175709349640793276740525586906647710401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5384159543287712338324298091640001453307251132587067525602381387237586383313413460883285138800701978792250049 : Int) * 9010884017946546147771489766435878482882470073753298327896534984524276038689180175709349640793276740525586906647710401 = (5384159543287712338324298091640001453307251132587067525602381387237586383313413460883285138800701978792250049 : Int) * 9010884017946546147771489766435878482882470073753298327896534984524276038689180175709349640793276740525586906647710401 := rfl
  have hBridge19 : (q11EdgeS004G020082P08LogP4 * (q11EdgeS004G020082P08LogY ^ 2)) = q11EdgeS004G020082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P08LogY ^ 2) 4 q11EdgeS004G020082P08LogP4 q11EdgeS004G020082P08LogP5 q11EdgeS004G020082P08LogP4_exact hBridge19
theorem q11EdgeS004G020082P08LogP6_exact : (q11EdgeS004G020082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P08LogP6 := by
  have hBridge1 : q11EdgeS004G020082P08LogP6 = N3.frac (30015218173881229340972713314716378256424657215708159449179409106978727335583170797565935513539559567682482738352171719007794714241) (3513345658713108353579826221903883887180735598254492906067168204616434456975725571639271604513302347058538197020672443737362411117395378263681) := rfl
  have hBridge2 : q11EdgeS004G020082P08LogP5 = N3.frac (5384159543287712338324298091640001453307251132587067525602381387237586383313413460883285138800701978792250049) (9010884017946546147771489766435878482882470073753298327896534984524276038689180175709349640793276740525586906647710401) := rfl
  have hBridge3 : q11EdgeS004G020082P08LogY = N3.frac (74664092703) (624419906591) := rfl
  have hInt4 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (74664092703 : Int) * (74664092703 : Int) * (389900219747113165241281 : Int) = (5574726739162177846209 : Int) * 624419906591 * 624419906591 := rfl
  have hBridge8 : (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) = N3.frac (5574726739162177846209) (389900219747113165241281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P08LogY ^ 2) = (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) := pow_two q11EdgeS004G020082P08LogY
  have hBridge10 : (q11EdgeS004G020082P08LogY ^ 2) = N3.frac (5574726739162177846209) (389900219747113165241281) := hBridge9.trans hBridge8
  have hInt11 : (9010884017946546147771489766435878482882470073753298327896534984524276038689180175709349640793276740525586906647710401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3513345658713108353579826221903883887180735598254492906067168204616434456975725571639271604513302347058538197020672443737362411117395378263681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5384159543287712338324298091640001453307251132587067525602381387237586383313413460883285138800701978792250049 : Int) * (5574726739162177846209 : Int) * (3513345658713108353579826221903883887180735598254492906067168204616434456975725571639271604513302347058538197020672443737362411117395378263681 : Int) = (30015218173881229340972713314716378256424657215708159449179409106978727335583170797565935513539559567682482738352171719007794714241 : Int) * 9010884017946546147771489766435878482882470073753298327896534984524276038689180175709349640793276740525586906647710401 * 389900219747113165241281 := rfl
  have hBridge15 : (q11EdgeS004G020082P08LogP5 * (q11EdgeS004G020082P08LogY ^ 2)) = N3.frac (30015218173881229340972713314716378256424657215708159449179409106978727335583170797565935513539559567682482738352171719007794714241) (3513345658713108353579826221903883887180735598254492906067168204616434456975725571639271604513302347058538197020672443737362411117395378263681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3513345658713108353579826221903883887180735598254492906067168204616434456975725571639271604513302347058538197020672443737362411117395378263681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3513345658713108353579826221903883887180735598254492906067168204616434456975725571639271604513302347058538197020672443737362411117395378263681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30015218173881229340972713314716378256424657215708159449179409106978727335583170797565935513539559567682482738352171719007794714241 : Int) * 3513345658713108353579826221903883887180735598254492906067168204616434456975725571639271604513302347058538197020672443737362411117395378263681 = (30015218173881229340972713314716378256424657215708159449179409106978727335583170797565935513539559567682482738352171719007794714241 : Int) * 3513345658713108353579826221903883887180735598254492906067168204616434456975725571639271604513302347058538197020672443737362411117395378263681 := rfl
  have hBridge19 : (q11EdgeS004G020082P08LogP5 * (q11EdgeS004G020082P08LogY ^ 2)) = q11EdgeS004G020082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P08LogY ^ 2) 5 q11EdgeS004G020082P08LogP5 q11EdgeS004G020082P08LogP6 q11EdgeS004G020082P08LogP5_exact hBridge19
def q11EdgeS004G020082P08LogPositive : QI := ⟨((66052254157 : Rat) / 274877906944), ((132104508317 : Rat) / 549755813888)⟩
theorem q11EdgeS004G020082P08LogPositive_exact : logPos q11EdgeS004G020082P08LogArgument q11EdgeS004G020082P08LogK = q11EdgeS004G020082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G020082P08LogArgument q11EdgeS004G020082P08LogK q11EdgeS004G020082P08LogDown q11EdgeS004G020082P08LogUp q11EdgeS004G020082P08LogY q11EdgeS004G020082P08LogH0 q11EdgeS004G020082P08LogP6 q11EdgeS004G020082P08LogPositive
    q11EdgeS004G020082P08LogDown_exact q11EdgeS004G020082P08LogUp_exact q11EdgeS004G020082P08LogY_exact q11EdgeS004G020082P08LogH0_exact q11EdgeS004G020082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P08LogDown = N3.frac (349541999647) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G020082P08LogUp = N3.frac (1398167998589) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G020082P08LogY = N3.frac (74664092703) (624419906591) := rfl
  have hBridge7 : q11EdgeS004G020082P08LogH0 = N3.frac (3485867615310242686801630738983049539770458147441818919848203900012701822764102168033245330547355643172966934906941329932) (3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385) := rfl
  have hBridge8 : q11EdgeS004G020082P08LogP6 = N3.frac (30015218173881229340972713314716378256424657215708159449179409106978727335583170797565935513539559567682482738352171719007794714241) (3513345658713108353579826221903883887180735598254492906067168204616434456975725571639271604513302347058538197020672443737362411117395378263681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (349541999647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349541999646 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G020082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (624419906591 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 624419906590 rfl
  have hInt15 : (0 : Int) * 624419906591 ≤ (74664092703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74664092703 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G020082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2166231512363579088590679641266759404969912021015489157733074682851446648740325994148538411899756447202022969390350146731529073901535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74664092703 : Int) * (3485867615310242686801630738983049539770458147441818919848203900012701822764102168033245330547355643172966934906941329932 : Int) * (2166231512363579088590679641266759404969912021015489157733074682851446648740325994148538411899756447202022969390350146731529073901535 : Int) = (260269142779909502072784752067004806783062972461377610130485622678594511772355999974597512545929639473376592291445634136224956686196 : Int) * 624419906591 * 3469190346909420266892023560077813215909750978395019856240165969041846274895334367648099611705411545102350959059368504385 := rfl
  have hBridge21 : (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogH0) = N3.frac (260269142779909502072784752067004806783062972461377610130485622678594511772355999974597512545929639473376592291445634136224956686196) (2166231512363579088590679641266759404969912021015489157733074682851446648740325994148538411899756447202022969390350146731529073901535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2166231512363579088590679641266759404969912021015489157733074682851446648740325994148538411899756447202022969390350146731529073901535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2166231512363579088590679641266759404969912021015489157733074682851446648740325994148538411899756447202022969390350146731529073901535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (260269142779909502072784752067004806783062972461377610130485622678594511772355999974597512545929639473376592291445634136224956686196 : Int) * (2166231512363579088590679641266759404969912021015489157733074682851446648740325994148538411899756447202022969390350146731529073901535 : Int) = (520538285559819004145569504134009613566125944922755220260971245357189023544711999949195025091859278946753184582891268272449913372392 : Int) * 1 * 2166231512363579088590679641266759404969912021015489157733074682851446648740325994148538411899756447202022969390350146731529073901535 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogH0)) = N3.frac (520538285559819004145569504134009613566125944922755220260971245357189023544711999949195025091859278946753184582891268272449913372392) (2166231512363579088590679641266759404969912021015489157733074682851446648740325994148538411899756447202022969390350146731529073901535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3513345658713108353579826221903883887180735598254492906067168204616434456975725571639271604513302347058538197020672443737362411117395378263681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2193802968035534483409576889943235615013504904596738963052533307498479178608256369797444054037474945567233484592653841814491539686638562030622801787821471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74664092703 : Int) * (30015218173881229340972713314716378256424657215708159449179409106978727335583170797565935513539559567682482738352171719007794714241 : Int) * (2193802968035534483409576889943235615013504904596738963052533307498479178608256369797444054037474945567233484592653841814491539686638562030622801787821471 : Int) = (2241059032235438480825990263123426080290104111688631884907036818842222142032942054996145455937837587219235494045523842689372851723683418283423 : Int) * 624419906591 * 3513345658713108353579826221903883887180735598254492906067168204616434456975725571639271604513302347058538197020672443737362411117395378263681 := rfl
  have hBridge31 : (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogP6) = N3.frac (2241059032235438480825990263123426080290104111688631884907036818842222142032942054996145455937837587219235494045523842689372851723683418283423) (2193802968035534483409576889943235615013504904596738963052533307498479178608256369797444054037474945567233484592653841814491539686638562030622801787821471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (624419906591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (74664092703 : Int) * (74664092703 : Int) * (389900219747113165241281 : Int) = (5574726739162177846209 : Int) * 624419906591 * 624419906591 := rfl
  have hBridge36 : (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) = N3.frac (5574726739162177846209) (389900219747113165241281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G020082P08LogY ^ 2) = (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogY) := pow_two q11EdgeS004G020082P08LogY
  have hBridge38 : (q11EdgeS004G020082P08LogY ^ 2) = N3.frac (5574726739162177846209) (389900219747113165241281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 389900219747113165241281 - (5574726739162177846209 : Int) * 1) * (389900219747113165241281 : Int) = (384325493007950987395072 : Int) * 1 * 389900219747113165241281 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G020082P08LogY ^ 2)) = N3.frac (384325493007950987395072) (389900219747113165241281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2193802968035534483409576889943235615013504904596738963052533307498479178608256369797444054037474945567233484592653841814491539686638562030622801787821471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (389900219747113165241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2162436347944134566017439483102001851075381149192178983616700397275607371006820449404329270517366595566527076855065661552049196041911079631134541167460352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (384325493007950987395072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2241059032235438480825990263123426080290104111688631884907036818842222142032942054996145455937837587219235494045523842689372851723683418283423 : Int) * 389900219747113165241281 * (2162436347944134566017439483102001851075381149192178983616700397275607371006820449404329270517366595566527076855065661552049196041911079631134541167460352 : Int) = (2241059032235438480825990263123426080290104111688631884907036818842222142032942054996145455937837587219235494045523842689372851723683418283423 : Int) * 2193802968035534483409576889943235615013504904596738963052533307498479178608256369797444054037474945567233484592653841814491539686638562030622801787821471 * (384325493007950987395072 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogP6) / ((1 : Rat) - (q11EdgeS004G020082P08LogY ^ 2))) = N3.frac (2241059032235438480825990263123426080290104111688631884907036818842222142032942054996145455937837587219235494045523842689372851723683418283423) (2162436347944134566017439483102001851075381149192178983616700397275607371006820449404329270517366595566527076855065661552049196041911079631134541167460352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2162436347944134566017439483102001851075381149192178983616700397275607371006820449404329270517366595566527076855065661552049196041911079631134541167460352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1081218173972067283008719741551000925537690574596089491808350198637803685503410224702164635258683297783263538427532830776024598020955539815567270583730176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2241059032235438480825990263123426080290104111688631884907036818842222142032942054996145455937837587219235494045523842689372851723683418283423 : Int) * (1081218173972067283008719741551000925537690574596089491808350198637803685503410224702164635258683297783263538427532830776024598020955539815567270583730176 : Int) = (2241059032235438480825990263123426080290104111688631884907036818842222142032942054996145455937837587219235494045523842689372851723683418283423 : Int) * 1 * 2162436347944134566017439483102001851075381149192178983616700397275607371006820449404329270517366595566527076855065661552049196041911079631134541167460352 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogP6) / ((1 : Rat) - (q11EdgeS004G020082P08LogY ^ 2)))) = N3.frac (2241059032235438480825990263123426080290104111688631884907036818842222142032942054996145455937837587219235494045523842689372851723683418283423) (1081218173972067283008719741551000925537690574596089491808350198637803685503410224702164635258683297783263538427532830776024598020955539815567270583730176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G020082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G020082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G020082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G020082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1398167998589 : Int) * 274877906944 - (349541999647 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G020082P08LogUp - q11EdgeS004G020082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1398167998588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (349541999647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1398167998588 : Int) = (1 : Int) * 1099511627776 * (349541999647 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G020082P08LogUp - q11EdgeS004G020082P08LogDown) / q11EdgeS004G020082P08LogDown) = N3.frac (1) (1398167998588) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2166231512363579088590679641266759404969912021015489157733074682851446648740325994148538411899756447202022969390350146731529073901535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1081218173972067283008719741551000925537690574596089491808350198637803685503410224702164635258683297783263538427532830776024598020955539815567270583730176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((520538285559819004145569504134009613566125944922755220260971245357189023544711999949195025091859278946753184582891268272449913372392 : Int) * 1081218173972067283008719741551000925537690574596089491808350198637803685503410224702164635258683297783263538427532830776024598020955539815567270583730176 - (2241059032235438480825990263123426080290104111688631884907036818842222142032942054996145455937837587219235494045523842689372851723683418283423 : Int) * 2166231512363579088590679641266759404969912021015489157733074682851446648740325994148538411899756447202022969390350146731529073901535) * (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 : Int) = (100028066612782698825666132994417976569350097816638051929180584026173541787826394001313534264712832607830863678903456014334180475880405875868555447341708257 : Int) * 2166231512363579088590679641266759404969912021015489157733074682851446648740325994148538411899756447202022969390350146731529073901535 * 1081218173972067283008719741551000925537690574596089491808350198637803685503410224702164635258683297783263538427532830776024598020955539815567270583730176 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogP6) / ((1 : Rat) - (q11EdgeS004G020082P08LogY ^ 2))))) = N3.frac (100028066612782698825666132994417976569350097816638051929180584026173541787826394001313534264712832607830863678903456014334180475880405875868555447341708257) (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G020082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((100028066612782698825666132994417976569350097816638051929180584026173541787826394001313534264712832607830863678903456014334180475880405875868555447341708257 : Int) * 1 + (0 : Int) * 416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760) * (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 : Int) = (100028066612782698825666132994417976569350097816638051929180584026173541787826394001313534264712832607830863678903456014334180475880405875868555447341708257 : Int) * 416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogP6) / ((1 : Rat) - (q11EdgeS004G020082P08LogY ^ 2))))) + ((q11EdgeS004G020082P08LogK : Rat) * L2.lo)) = N3.frac (100028066612782698825666132994417976569350097816638051929180584026173541787826394001313534264712832607830863678903456014334180475880405875868555447341708257) (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2166231512363579088590679641266759404969912021015489157733074682851446648740325994148538411899756447202022969390350146731529073901535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1081218173972067283008719741551000925537690574596089491808350198637803685503410224702164635258683297783263538427532830776024598020955539815567270583730176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((520538285559819004145569504134009613566125944922755220260971245357189023544711999949195025091859278946753184582891268272449913372392 : Int) * 1081218173972067283008719741551000925537690574596089491808350198637803685503410224702164635258683297783263538427532830776024598020955539815567270583730176 + (2241059032235438480825990263123426080290104111688631884907036818842222142032942054996145455937837587219235494045523842689372851723683418283423 : Int) * 2166231512363579088590679641266759404969912021015489157733074682851446648740325994148538411899756447202022969390350146731529073901535) * (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 : Int) = (100028066614508314280487420624653989071955135898461432095180830577551960138334905050678899647059864608902998621062267344749233834751222971695791679419943967 : Int) * 2166231512363579088590679641266759404969912021015489157733074682851446648740325994148538411899756447202022969390350146731529073901535 * 1081218173972067283008719741551000925537690574596089491808350198637803685503410224702164635258683297783263538427532830776024598020955539815567270583730176 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogP6) / ((1 : Rat) - (q11EdgeS004G020082P08LogY ^ 2))))) = N3.frac (100028066614508314280487420624653989071955135898461432095180830577551960138334905050678899647059864608902998621062267344749233834751222971695791679419943967) (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1398167998588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((100028066614508314280487420624653989071955135898461432095180830577551960138334905050678899647059864608902998621062267344749233834751222971695791679419943967 : Int) * 1398167998588 + (1 : Int) * 416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760) * (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 : Int) = (100028066614806038872524738763758195657224055695461310238997111878092956658666826182923011638779757723952894018537398204223549448773645968959159997794323487 : Int) * 416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 * 1398167998588 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogP6) / ((1 : Rat) - (q11EdgeS004G020082P08LogY ^ 2))))) + ((q11EdgeS004G020082P08LogUp - q11EdgeS004G020082P08LogDown) / q11EdgeS004G020082P08LogDown)) = N3.frac (100028066614806038872524738763758195657224055695461310238997111878092956658666826182923011638779757723952894018537398204223549448773645968959159997794323487) (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G020082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((100028066614806038872524738763758195657224055695461310238997111878092956658666826182923011638779757723952894018537398204223549448773645968959159997794323487 : Int) * 1 + (0 : Int) * 416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760) * (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 : Int) = (100028066614806038872524738763758195657224055695461310238997111878092956658666826182923011638779757723952894018537398204223549448773645968959159997794323487 : Int) * 416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogP6) / ((1 : Rat) - (q11EdgeS004G020082P08LogY ^ 2))))) + ((q11EdgeS004G020082P08LogUp - q11EdgeS004G020082P08LogDown) / q11EdgeS004G020082P08LogDown)) + ((q11EdgeS004G020082P08LogK : Rat) * L2.hi)) = N3.frac (100028066614806038872524738763758195657224055695461310238997111878092956658666826182923011638779757723952894018537398204223549448773645968959159997794323487) (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (264209016628 : Int) * 416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 ≤ (100028066612782698825666132994417976569350097816638051929180584026173541787826394001313534264712832607830863678903456014334180475880405875868555447341708257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96401064944071351398308111991388838088351126362101059332522616156630764800384442641778813251325538748231329157933596401794998321517714660297082986563633152 rfl
  have hInt114 : (100028066612782698825666132994417976569350097816638051929180584026173541787826394001313534264712832607830863678903456014334180475880405875868555447341708257 : Int) * 1099511627776 < ((264209016628 : Int)+1) * 416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319867932035174552560048988505746518243659744857393395013692210318923654118428493868554571323267530898325133136666543446974471916550168168696316188172484607 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogP6) / ((1 : Rat) - (q11EdgeS004G020082P08LogY ^ 2))))) + ((q11EdgeS004G020082P08LogK : Rat) * L2.lo))) = N3.frac (264209016628) 1099511627776 := root129_rdn_cert (264209016628 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((264209016634 : Int)-1) * 416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 < (100028066614806038872524738763758195657224055695461310238997111878092956658666826182923011638779757723952894018537398204223549448773645968959159997794323487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239741988513715576367651692358473466892917673899117845973805014394083055363091079199078773968791589900422922870075065901263282152014680435397776206391672831 rfl
  have hInt118 : (100028066614806038872524738763758195657224055695461310238997111878092956658666826182923011638779757723952894018537398204223549448773645968959159997794323487 : Int) * 1099511627776 ≤ (264209016634 : Int) * 416268996979245903958357100497135356332010871219494454346214826475554418918812936510333384574593069646556462294600139848769470238067882828993399174736117760 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176527008465530327590705408138661889439093197320376608372409812081471363555721857311254610605801479746133539424525073947506188086053202393595622968344444928 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogP6) / ((1 : Rat) - (q11EdgeS004G020082P08LogY ^ 2))))) + ((q11EdgeS004G020082P08LogUp - q11EdgeS004G020082P08LogDown) / q11EdgeS004G020082P08LogDown)) + ((q11EdgeS004G020082P08LogK : Rat) * L2.hi))) = N3.frac (264209016634) 1099511627776 := root129_rup_cert (264209016634 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G020082P08LogPositive.lo = N3.frac (66052254157) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G020082P08LogPositive.hi = N3.frac (132104508317) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (264209016628 : Int) * 274877906944 = (66052254157 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogP6) / ((1 : Rat) - (q11EdgeS004G020082P08LogY ^ 2))))) + ((q11EdgeS004G020082P08LogK : Rat) * L2.lo))) = q11EdgeS004G020082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (264209016634 : Int) * 549755813888 = (132104508317 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082P08LogY * q11EdgeS004G020082P08LogP6) / ((1 : Rat) - (q11EdgeS004G020082P08LogY ^ 2))))) + ((q11EdgeS004G020082P08LogUp - q11EdgeS004G020082P08LogDown) / q11EdgeS004G020082P08LogDown)) + ((q11EdgeS004G020082P08LogK : Rat) * L2.hi))) = q11EdgeS004G020082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G020082P08LogValue : QI := ⟨((66052254157 : Rat) / 274877906944), ((132104508317 : Rat) / 549755813888)⟩
theorem q11EdgeS004G020082P08LogValue_exact : logI q11EdgeS004G020082P08LogArgument = q11EdgeS004G020082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G020082P08LogArgument q11EdgeS004G020082P08LogK q11EdgeS004G020082P08LogPositive q11EdgeS004G020082P08LogValue q11EdgeS004G020082P08LogK_exact q11EdgeS004G020082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P08LogArgument = N3.frac (42155245598342102314792269382084836978107521) (33150653393527298359355878426495338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33150653393527298359355878426495338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33150653393527298359355878426495338024999999 rfl
  have hInt7 : (0 : Int) * 33150653393527298359355878426495338025000000 < (42155245598342102314792269382084836978107521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42155245598342102314792269382084836978107520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G020082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P08LogPositive.lo = N3.frac (66052254157) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G020082P08LogPositive.hi = N3.frac (132104508317) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G020082P08LogValue.lo = N3.frac (66052254157) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G020082P08LogValue.hi = N3.frac (132104508317) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (66052254157 : Int) * 274877906944 = (66052254157 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G020082P08LogPositive.lo = q11EdgeS004G020082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (132104508317 : Int) * 549755813888 = (132104508317 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G020082P08LogPositive.hi = q11EdgeS004G020082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G020082P08AtanMagnitude : Rat := ((4721123894325836527039 : Rat) / 4457155457550000000000)
def q11EdgeS004G020082P08AtanReduced : Rat := ((4457155457550000000000 : Rat) / 4721123894325836527039)
def q11EdgeS004G020082P08AtanRatio : Rat := ((3665250147222490418883 : Rat) / 32255961949953346108156)
def q11EdgeS004G020082P08AtanDown : Rat := ((124937683205 : Rat) / 1099511627776)
def q11EdgeS004G020082P08AtanUp : Rat := ((62468841603 : Rat) / 549755813888)
def q11EdgeS004G020082P08AtanIndex : Nat := 3
theorem q11EdgeS004G020082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G020082P08AtanArgument = q11EdgeS004G020082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G020082P08AtanArgument = N3.frac (4721123894325836527039) (4457155457550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt5 : (0 : Int) * 4457155457550000000000 ≤ (4721123894325836527039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4721123894325836527039 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G020082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G020082P08AtanMagnitude = N3.frac (4721123894325836527039) (4457155457550000000000) := rfl
  have hInt8 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4721123894325836527039 : Int) * 4457155457550000000000 = (4721123894325836527039 : Int) * 4457155457550000000000 := rfl
  have hBridge11 : q11EdgeS004G020082P08AtanArgument = q11EdgeS004G020082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G020082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G020082P08AtanMagnitude = q11EdgeS004G020082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G020082P08AtanMagnitude = N3.frac (4721123894325836527039) (4457155457550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt5 : (1 : Int) * 4457155457550000000000 < (4721123894325836527039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263968436775836527038 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G020082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4721123894325836527039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4721123894325836527039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4457155457550000000000 * (4721123894325836527039 : Int) = (4457155457550000000000 : Int) * 1 * (4721123894325836527039 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G020082P08AtanMagnitude) = N3.frac (4457155457550000000000) (4721123894325836527039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G020082P08AtanReduced = N3.frac (4457155457550000000000) (4721123894325836527039) := rfl
  have hInt14 : (4721123894325836527039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4721123894325836527039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4457155457550000000000 : Int) * 4721123894325836527039 = (4457155457550000000000 : Int) * 4721123894325836527039 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G020082P08AtanMagnitude) = q11EdgeS004G020082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G020082P08AtanIndex_exact : atIdx q11EdgeS004G020082P08AtanReduced = q11EdgeS004G020082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G020082P08AtanReduced = N3.frac (4457155457550000000000) (4721123894325836527039) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4721123894325836527039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4721123894325836527038 rfl
  have hInt12 : (1 : Int) * 4721123894325836527039 ≤ (4457155457550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30936119766074163472961 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4721123894325836527039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4721123894325836527038 rfl
  have hInt24 : (3 : Int) * 4721123894325836527039 ≤ (4457155457550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21493871977422490418883 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (4721123894325836527039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4721123894325836527038 rfl
  have hInt36 : (5 : Int) * 4721123894325836527039 ≤ (4457155457550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12051624188770817364805 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G020082P08AtanIndex]
theorem q11EdgeS004G020082P08AtanRatio_exact : (q11EdgeS004G020082P08AtanReduced - (q11EdgeS004G020082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G020082P08AtanReduced * ((q11EdgeS004G020082P08AtanIndex : Rat) / 4)) = q11EdgeS004G020082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G020082P08AtanReduced = N3.frac (4457155457550000000000) (4721123894325836527039) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G020082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G020082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G020082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G020082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4721123894325836527039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18884495577303346108156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4457155457550000000000 : Int) * 4 - (3 : Int) * 4721123894325836527039) * (18884495577303346108156 : Int) = (3665250147222490418883 : Int) * 4721123894325836527039 * 4 := rfl
  have hBridge16 : (q11EdgeS004G020082P08AtanReduced - ((q11EdgeS004G020082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (3665250147222490418883) (18884495577303346108156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4721123894325836527039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4721123894325836527039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4457155457550000000000 : Int) * (3 : Int) * (4721123894325836527039 : Int) = (3342866593162500000000 : Int) * 4721123894325836527039 * 4 := rfl
  have hBridge22 : (q11EdgeS004G020082P08AtanReduced * ((q11EdgeS004G020082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (3342866593162500000000) (4721123894325836527039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4721123894325836527039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4721123894325836527039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4721123894325836527039 + (3342866593162500000000 : Int) * 1) * (4721123894325836527039 : Int) = (8063990487488336527039 : Int) * 1 * 4721123894325836527039 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G020082P08AtanReduced * ((q11EdgeS004G020082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8063990487488336527039) (4721123894325836527039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (18884495577303346108156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4721123894325836527039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32255961949953346108156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8063990487488336527039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3665250147222490418883 : Int) * 4721123894325836527039 * (32255961949953346108156 : Int) = (3665250147222490418883 : Int) * 18884495577303346108156 * (8063990487488336527039 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082P08AtanReduced - ((q11EdgeS004G020082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P08AtanReduced * ((q11EdgeS004G020082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3665250147222490418883) (32255961949953346108156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G020082P08AtanRatio = N3.frac (3665250147222490418883) (32255961949953346108156) := rfl
  have hInt35 : (32255961949953346108156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (32255961949953346108156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3665250147222490418883 : Int) * 32255961949953346108156 = (3665250147222490418883 : Int) * 32255961949953346108156 := rfl
  have hBridge38 : ((q11EdgeS004G020082P08AtanReduced - ((q11EdgeS004G020082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P08AtanReduced * ((q11EdgeS004G020082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G020082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G020082P08AtanDown_exact : rdn q11EdgeS004G020082P08AtanRatio = q11EdgeS004G020082P08AtanDown := by
  have hBridge1 : q11EdgeS004G020082P08AtanRatio = N3.frac (3665250147222490418883) (32255961949953346108156) := rfl
  have hInt2 : 0 < (32255961949953346108156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (124937683205 : Int) * 32255961949953346108156 ≤ (3665250147222490418883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3018865112097422974228 rfl
  have hInt4 : (3665250147222490418883 : Int) * 1099511627776 < ((124937683205 : Int)+1) * 32255961949953346108156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29237096837855923133927 rfl
  have hBridge5 : (rdn q11EdgeS004G020082P08AtanRatio) = N3.frac (124937683205) 1099511627776 := root129_rdn_cert (124937683205 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P08AtanDown = N3.frac (124937683205) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124937683205 : Int) * 1099511627776 = (124937683205 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G020082P08AtanRatio) = q11EdgeS004G020082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G020082P08AtanUp_exact : rup q11EdgeS004G020082P08AtanRatio = q11EdgeS004G020082P08AtanUp := by
  have hBridge1 : q11EdgeS004G020082P08AtanRatio = N3.frac (3665250147222490418883) (32255961949953346108156) := rfl
  have hInt2 : 0 < (32255961949953346108156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((124937683206 : Int)-1) * 32255961949953346108156 < (3665250147222490418883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3018865112097422974227 rfl
  have hInt4 : (3665250147222490418883 : Int) * 1099511627776 ≤ (124937683206 : Int) * 32255961949953346108156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29237096837855923133928 rfl
  have hBridge5 : (rup q11EdgeS004G020082P08AtanRatio) = N3.frac (124937683206) 1099511627776 := root129_rup_cert (124937683206 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P08AtanUp = N3.frac (62468841603) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124937683206 : Int) * 549755813888 = (62468841603 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G020082P08AtanRatio) = q11EdgeS004G020082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G020082P08AtanH0 : Rat := ((1781856394787653960103152380594515371621680015564549753000570680755878144314710025419538573262688886410423714413044170372793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G020082P08AtanH1 : Rat := ((489625394976779368741988208788306549241051847158153728845081589314721109220007863056246520151415391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G020082P08AtanH2 : Rat := ((1213244689498281542712540186392899448513617314697820919040625116691266214893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G020082P08AtanH3 : Rat := ((143250973293660590344011728889992453982390313461199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G020082P08AtanH4 : Rat := ((13157699193599224470119711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G020082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P08AtanP1 : Rat := ((15609424684632939072025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G020082P08AtanP2 : Rat := ((243654138985228129405070789599095868137600625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G020082P08AtanP3 : Rat := ((3803300931589004899131018885344069629087758064966852204597560015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G020082P08AtanP4 : Rat := ((59367339444632866177764419108509052123479600445385449981152800690831605762368932000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G020082P08AtanP5 : Rat := ((926690013788035021369543760754652692773287988395004570850173905283707026883462980958389354003205069125009765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G020082P08AtanP6 : Rat := ((14465097976225792523804057206415706282952108430958782213604344585047716925379118416319695546246686623975281552615689347273750244140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G020082P08AtanH6_exact : hsum (-q11EdgeS004G020082P08AtanDown ^ 2) 6 0 = q11EdgeS004G020082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G020082P08AtanDown = N3.frac (124937683205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124937683205 : Int) * (124937683205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15609424684632939072025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P08AtanDown ^ 2) = (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) := pow_two q11EdgeS004G020082P08AtanDown
  have hBridge8 : (q11EdgeS004G020082P08AtanDown ^ 2) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P08AtanDown ^ 2)) = N3.frac (-15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G020082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G020082P08AtanH5_exact : hsum (-q11EdgeS004G020082P08AtanDown ^ 2) 5 1 = q11EdgeS004G020082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G020082P08AtanDown = N3.frac (124937683205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124937683205 : Int) * (124937683205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15609424684632939072025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P08AtanDown ^ 2) = (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) := pow_two q11EdgeS004G020082P08AtanDown
  have hBridge8 : (q11EdgeS004G020082P08AtanDown ^ 2) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P08AtanDown ^ 2)) = N3.frac (-15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15609424684632939072025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH6)) = q11EdgeS004G020082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P08AtanDown ^ 2) 5 0 q11EdgeS004G020082P08AtanH6 q11EdgeS004G020082P08AtanH5 q11EdgeS004G020082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9cad1688b46657c6 : q11EdgeS004G020082P08AtanH4 = N3.frac (13157699193599224470119711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P08AtanH4_exact : hsum (-q11EdgeS004G020082P08AtanDown ^ 2) 4 2 = q11EdgeS004G020082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G020082P08AtanDown = N3.frac (124937683205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124937683205 : Int) * (124937683205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15609424684632939072025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P08AtanDown ^ 2) = (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) := pow_two q11EdgeS004G020082P08AtanDown
  have hBridge8 : (q11EdgeS004G020082P08AtanDown ^ 2) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P08AtanDown ^ 2)) = N3.frac (-15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P08AtanH4 = N3.frac (13157699193599224470119711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9cad1688b46657c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15609424684632939072025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15609424684632939072025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH5) = N3.frac (-15609424684632939072025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15609424684632939072025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13157699193599224470119711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH5)) = N3.frac (13157699193599224470119711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13157699193599224470119711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13157699193599224470119711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH5)) = q11EdgeS004G020082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P08AtanDown ^ 2) 4 1 q11EdgeS004G020082P08AtanH5 q11EdgeS004G020082P08AtanH4 q11EdgeS004G020082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fa9326df3c874fdb : q11EdgeS004G020082P08AtanH3 = N3.frac (143250973293660590344011728889992453982390313461199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P08AtanH3_exact : hsum (-q11EdgeS004G020082P08AtanDown ^ 2) 3 3 = q11EdgeS004G020082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G020082P08AtanDown = N3.frac (124937683205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124937683205 : Int) * (124937683205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15609424684632939072025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P08AtanDown ^ 2) = (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) := pow_two q11EdgeS004G020082P08AtanDown
  have hBridge8 : (q11EdgeS004G020082P08AtanDown ^ 2) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P08AtanDown ^ 2)) = N3.frac (-15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P08AtanH3 = N3.frac (143250973293660590344011728889992453982390313461199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa9326df3c874fdb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P08AtanH4 = N3.frac (13157699193599224470119711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9cad1688b46657c6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15609424684632939072025 : Int) * (13157699193599224470119711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-205384114585542651164724221274223566221001184775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH4) = N3.frac (-205384114585542651164724221274223566221001184775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-205384114585542651164724221274223566221001184775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143250973293660590344011728889992453982390313461199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH4)) = N3.frac (143250973293660590344011728889992453982390313461199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143250973293660590344011728889992453982390313461199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143250973293660590344011728889992453982390313461199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH4)) = q11EdgeS004G020082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P08AtanDown ^ 2) 3 2 q11EdgeS004G020082P08AtanH4 q11EdgeS004G020082P08AtanH3 q11EdgeS004G020082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ef9d17e8b49276cb : q11EdgeS004G020082P08AtanH2 = N3.frac (1213244689498281542712540186392899448513617314697820919040625116691266214893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P08AtanH2_exact : hsum (-q11EdgeS004G020082P08AtanDown ^ 2) 2 4 = q11EdgeS004G020082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G020082P08AtanDown = N3.frac (124937683205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124937683205 : Int) * (124937683205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15609424684632939072025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P08AtanDown ^ 2) = (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) := pow_two q11EdgeS004G020082P08AtanDown
  have hBridge8 : (q11EdgeS004G020082P08AtanDown ^ 2) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P08AtanDown ^ 2)) = N3.frac (-15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P08AtanH2 = N3.frac (1213244689498281542712540186392899448513617314697820919040625116691266214893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef9d17e8b49276cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P08AtanH3 = N3.frac (143250973293660590344011728889992453982390313461199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa9326df3c874fdb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15609424684632939072025 : Int) * (143250973293660590344011728889992453982390313461199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2236065278627759537736996324388616590965805167396603787529596160903857975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH3) = N3.frac (-2236065278627759537736996324388616590965805167396603787529596160903857975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2236065278627759537736996324388616590965805167396603787529596160903857975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213244689498281542712540186392899448513617314697820919040625116691266214893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH3)) = N3.frac (1213244689498281542712540186392899448513617314697820919040625116691266214893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213244689498281542712540186392899448513617314697820919040625116691266214893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213244689498281542712540186392899448513617314697820919040625116691266214893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH3)) = q11EdgeS004G020082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P08AtanDown ^ 2) 2 3 q11EdgeS004G020082P08AtanH3 q11EdgeS004G020082P08AtanH2 q11EdgeS004G020082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3f487e5126ead2d3 : q11EdgeS004G020082P08AtanH1 = N3.frac (489625394976779368741988208788306549241051847158153728845081589314721109220007863056246520151415391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P08AtanH1_exact : hsum (-q11EdgeS004G020082P08AtanDown ^ 2) 1 5 = q11EdgeS004G020082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G020082P08AtanDown = N3.frac (124937683205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124937683205 : Int) * (124937683205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15609424684632939072025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P08AtanDown ^ 2) = (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) := pow_two q11EdgeS004G020082P08AtanDown
  have hBridge8 : (q11EdgeS004G020082P08AtanDown ^ 2) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P08AtanDown ^ 2)) = N3.frac (-15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P08AtanH1 = N3.frac (489625394976779368741988208788306549241051847158153728845081589314721109220007863056246520151415391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f487e5126ead2d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P08AtanH2 = N3.frac (1213244689498281542712540186392899448513617314697820919040625116691266214893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef9d17e8b49276cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15609424684632939072025 : Int) * (1213244689498281542712540186392899448513617314697820919040625116691266214893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3787610320950860291261805336859989232172897506233061012685022092211647435320103999057721930933665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH2) = N3.frac (-3787610320950860291261805336859989232172897506233061012685022092211647435320103999057721930933665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3787610320950860291261805336859989232172897506233061012685022092211647435320103999057721930933665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489625394976779368741988208788306549241051847158153728845081589314721109220007863056246520151415391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH2)) = N3.frac (489625394976779368741988208788306549241051847158153728845081589314721109220007863056246520151415391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489625394976779368741988208788306549241051847158153728845081589314721109220007863056246520151415391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489625394976779368741988208788306549241051847158153728845081589314721109220007863056246520151415391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH2)) = q11EdgeS004G020082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P08AtanDown ^ 2) 1 4 q11EdgeS004G020082P08AtanH2 q11EdgeS004G020082P08AtanH1 q11EdgeS004G020082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e05ca4c0f9a1e565 : q11EdgeS004G020082P08AtanH0 = N3.frac (1781856394787653960103152380594515371621680015564549753000570680755878144314710025419538573262688886410423714413044170372793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P08AtanH0_exact : hsum (-q11EdgeS004G020082P08AtanDown ^ 2) 0 6 = q11EdgeS004G020082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G020082P08AtanDown = N3.frac (124937683205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124937683205 : Int) * (124937683205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15609424684632939072025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P08AtanDown ^ 2) = (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) := pow_two q11EdgeS004G020082P08AtanDown
  have hBridge8 : (q11EdgeS004G020082P08AtanDown ^ 2) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P08AtanDown ^ 2)) = N3.frac (-15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P08AtanH0 = N3.frac (1781856394787653960103152380594515371621680015564549753000570680755878144314710025419538573262688886410423714413044170372793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e05ca4c0f9a1e565
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P08AtanH1 = N3.frac (489625394976779368741988208788306549241051847158153728845081589314721109220007863056246520151415391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f487e5126ead2d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15609424684632939072025 : Int) * (489625394976779368741988208788306549241051847158153728845081589314721109220007863056246520151415391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-7642770726573692528399605603571857288806098866102141391076253326790657742960922458805656560446630774657183764069842536775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH1) = N3.frac (-7642770726573692528399605603571857288806098866102141391076253326790657742960922458805656560446630774657183764069842536775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-7642770726573692528399605603571857288806098866102141391076253326790657742960922458805656560446630774657183764069842536775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1781856394787653960103152380594515371621680015564549753000570680755878144314710025419538573262688886410423714413044170372793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH1)) = N3.frac (1781856394787653960103152380594515371621680015564549753000570680755878144314710025419538573262688886410423714413044170372793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1781856394787653960103152380594515371621680015564549753000570680755878144314710025419538573262688886410423714413044170372793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1781856394787653960103152380594515371621680015564549753000570680755878144314710025419538573262688886410423714413044170372793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P08AtanDown ^ 2)) * q11EdgeS004G020082P08AtanH1)) = q11EdgeS004G020082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P08AtanDown ^ 2) 0 5 q11EdgeS004G020082P08AtanH1 q11EdgeS004G020082P08AtanH0 q11EdgeS004G020082P08AtanH1_exact hBridge33
theorem q11EdgeS004G020082P08AtanP0_exact : (q11EdgeS004G020082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G020082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5b728b0b141032aa : q11EdgeS004G020082P08AtanP1 = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P08AtanP1_exact : (q11EdgeS004G020082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G020082P08AtanP1 = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b728b0b141032aa
  have hBridge2 : q11EdgeS004G020082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P08AtanDown = N3.frac (124937683205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124937683205 : Int) * (124937683205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15609424684632939072025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P08AtanDown ^ 2) = (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) := pow_two q11EdgeS004G020082P08AtanDown
  have hBridge10 : (q11EdgeS004G020082P08AtanDown ^ 2) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15609424684632939072025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15609424684632939072025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P08AtanP0 * (q11EdgeS004G020082P08AtanDown ^ 2)) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15609424684632939072025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15609424684632939072025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P08AtanP0 * (q11EdgeS004G020082P08AtanDown ^ 2)) = q11EdgeS004G020082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P08AtanDown ^ 2) 0 q11EdgeS004G020082P08AtanP0 q11EdgeS004G020082P08AtanP1 q11EdgeS004G020082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_44ed101781ccc81c : q11EdgeS004G020082P08AtanP2 = N3.frac (243654138985228129405070789599095868137600625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P08AtanP2_exact : (q11EdgeS004G020082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G020082P08AtanP2 = N3.frac (243654138985228129405070789599095868137600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_44ed101781ccc81c
  have hBridge2 : q11EdgeS004G020082P08AtanP1 = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b728b0b141032aa
  have hBridge3 : q11EdgeS004G020082P08AtanDown = N3.frac (124937683205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124937683205 : Int) * (124937683205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15609424684632939072025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P08AtanDown ^ 2) = (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) := pow_two q11EdgeS004G020082P08AtanDown
  have hBridge10 : (q11EdgeS004G020082P08AtanDown ^ 2) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15609424684632939072025 : Int) * (15609424684632939072025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (243654138985228129405070789599095868137600625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P08AtanP1 * (q11EdgeS004G020082P08AtanDown ^ 2)) = N3.frac (243654138985228129405070789599095868137600625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (243654138985228129405070789599095868137600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (243654138985228129405070789599095868137600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P08AtanP1 * (q11EdgeS004G020082P08AtanDown ^ 2)) = q11EdgeS004G020082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P08AtanDown ^ 2) 1 q11EdgeS004G020082P08AtanP1 q11EdgeS004G020082P08AtanP2 q11EdgeS004G020082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_687b255d52816de6 : q11EdgeS004G020082P08AtanP3 = N3.frac (3803300931589004899131018885344069629087758064966852204597560015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P08AtanP3_exact : (q11EdgeS004G020082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G020082P08AtanP3 = N3.frac (3803300931589004899131018885344069629087758064966852204597560015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_687b255d52816de6
  have hBridge2 : q11EdgeS004G020082P08AtanP2 = N3.frac (243654138985228129405070789599095868137600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_44ed101781ccc81c
  have hBridge3 : q11EdgeS004G020082P08AtanDown = N3.frac (124937683205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124937683205 : Int) * (124937683205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15609424684632939072025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P08AtanDown ^ 2) = (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) := pow_two q11EdgeS004G020082P08AtanDown
  have hBridge10 : (q11EdgeS004G020082P08AtanDown ^ 2) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (243654138985228129405070789599095868137600625 : Int) * (15609424684632939072025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3803300931589004899131018885344069629087758064966852204597560015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P08AtanP2 * (q11EdgeS004G020082P08AtanDown ^ 2)) = N3.frac (3803300931589004899131018885344069629087758064966852204597560015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3803300931589004899131018885344069629087758064966852204597560015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3803300931589004899131018885344069629087758064966852204597560015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P08AtanP2 * (q11EdgeS004G020082P08AtanDown ^ 2)) = q11EdgeS004G020082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P08AtanDown ^ 2) 2 q11EdgeS004G020082P08AtanP2 q11EdgeS004G020082P08AtanP3 q11EdgeS004G020082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b924dcc646070899 : q11EdgeS004G020082P08AtanP4 = N3.frac (59367339444632866177764419108509052123479600445385449981152800690831605762368932000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P08AtanP4_exact : (q11EdgeS004G020082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G020082P08AtanP4 = N3.frac (59367339444632866177764419108509052123479600445385449981152800690831605762368932000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b924dcc646070899
  have hBridge2 : q11EdgeS004G020082P08AtanP3 = N3.frac (3803300931589004899131018885344069629087758064966852204597560015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_687b255d52816de6
  have hBridge3 : q11EdgeS004G020082P08AtanDown = N3.frac (124937683205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124937683205 : Int) * (124937683205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15609424684632939072025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P08AtanDown ^ 2) = (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) := pow_two q11EdgeS004G020082P08AtanDown
  have hBridge10 : (q11EdgeS004G020082P08AtanDown ^ 2) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3803300931589004899131018885344069629087758064966852204597560015625 : Int) * (15609424684632939072025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (59367339444632866177764419108509052123479600445385449981152800690831605762368932000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P08AtanP3 * (q11EdgeS004G020082P08AtanDown ^ 2)) = N3.frac (59367339444632866177764419108509052123479600445385449981152800690831605762368932000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59367339444632866177764419108509052123479600445385449981152800690831605762368932000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (59367339444632866177764419108509052123479600445385449981152800690831605762368932000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P08AtanP3 * (q11EdgeS004G020082P08AtanDown ^ 2)) = q11EdgeS004G020082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P08AtanDown ^ 2) 3 q11EdgeS004G020082P08AtanP3 q11EdgeS004G020082P08AtanP4 q11EdgeS004G020082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_39289b037109d80b : q11EdgeS004G020082P08AtanP5 = N3.frac (926690013788035021369543760754652692773287988395004570850173905283707026883462980958389354003205069125009765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P08AtanP5_exact : (q11EdgeS004G020082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G020082P08AtanP5 = N3.frac (926690013788035021369543760754652692773287988395004570850173905283707026883462980958389354003205069125009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_39289b037109d80b
  have hBridge2 : q11EdgeS004G020082P08AtanP4 = N3.frac (59367339444632866177764419108509052123479600445385449981152800690831605762368932000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b924dcc646070899
  have hBridge3 : q11EdgeS004G020082P08AtanDown = N3.frac (124937683205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124937683205 : Int) * (124937683205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15609424684632939072025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P08AtanDown ^ 2) = (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) := pow_two q11EdgeS004G020082P08AtanDown
  have hBridge10 : (q11EdgeS004G020082P08AtanDown ^ 2) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59367339444632866177764419108509052123479600445385449981152800690831605762368932000390625 : Int) * (15609424684632939072025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (926690013788035021369543760754652692773287988395004570850173905283707026883462980958389354003205069125009765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P08AtanP4 * (q11EdgeS004G020082P08AtanDown ^ 2)) = N3.frac (926690013788035021369543760754652692773287988395004570850173905283707026883462980958389354003205069125009765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (926690013788035021369543760754652692773287988395004570850173905283707026883462980958389354003205069125009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (926690013788035021369543760754652692773287988395004570850173905283707026883462980958389354003205069125009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P08AtanP4 * (q11EdgeS004G020082P08AtanDown ^ 2)) = q11EdgeS004G020082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P08AtanDown ^ 2) 4 q11EdgeS004G020082P08AtanP4 q11EdgeS004G020082P08AtanP5 q11EdgeS004G020082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b15efd06b50b7788 : q11EdgeS004G020082P08AtanP6 = N3.frac (14465097976225792523804057206415706282952108430958782213604344585047716925379118416319695546246686623975281552615689347273750244140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G020082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P08AtanP6_exact : (q11EdgeS004G020082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G020082P08AtanP6 = N3.frac (14465097976225792523804057206415706282952108430958782213604344585047716925379118416319695546246686623975281552615689347273750244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b15efd06b50b7788
  have hBridge2 : q11EdgeS004G020082P08AtanP5 = N3.frac (926690013788035021369543760754652692773287988395004570850173905283707026883462980958389354003205069125009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_39289b037109d80b
  have hBridge3 : q11EdgeS004G020082P08AtanDown = N3.frac (124937683205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124937683205 : Int) * (124937683205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15609424684632939072025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P08AtanDown ^ 2) = (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanDown) := pow_two q11EdgeS004G020082P08AtanDown
  have hBridge10 : (q11EdgeS004G020082P08AtanDown ^ 2) = N3.frac (15609424684632939072025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (926690013788035021369543760754652692773287988395004570850173905283707026883462980958389354003205069125009765625 : Int) * (15609424684632939072025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14465097976225792523804057206415706282952108430958782213604344585047716925379118416319695546246686623975281552615689347273750244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P08AtanP5 * (q11EdgeS004G020082P08AtanDown ^ 2)) = N3.frac (14465097976225792523804057206415706282952108430958782213604344585047716925379118416319695546246686623975281552615689347273750244140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14465097976225792523804057206415706282952108430958782213604344585047716925379118416319695546246686623975281552615689347273750244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14465097976225792523804057206415706282952108430958782213604344585047716925379118416319695546246686623975281552615689347273750244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P08AtanP5 * (q11EdgeS004G020082P08AtanDown ^ 2)) = q11EdgeS004G020082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P08AtanDown ^ 2) 5 q11EdgeS004G020082P08AtanP5 q11EdgeS004G020082P08AtanP6 q11EdgeS004G020082P08AtanP5_exact hBridge19
def q11EdgeS004G020082P08AtanSeries : QI := ⟨((3498719727074863306439901458226628160417381685235031737085430665996383006827978547294593760117216635522298869908012813144356401729657188282748678962670641405095 : Rat) / (9009 * 2 ^ 520)), ((3498719727105491967987975649016559246827546244331411354633552229088482772984783512777746733217691852558682267969038782639367886030530659214886206804811904131929 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G020082P08AtanShifted : QI := ⟨((11156735694819324289530272904663643111567919282880901534914245881677326620508997372012569184488885109105730422626380560751472171795516713679235853471257943737084456456934075859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11156735694833929173477166917043284366885273738469166836282631069971544343102983085082033988361036464240298383347580307616700212269233638564587866027851832186222973698620576301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G020082P08AtanPositive : QI := ⟨((12004637283626567756495801710822114090044159075462759721605151256701072811081718567526571959338850887246378442650272786793529003190498456842515905950763111957261946033525435859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((12004637283641172640516420663168096200628885595997824624879335765477295460396841710433981936640526525043304854025882710038187889007478353427173014167911704171444055037843657261 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G020082P08AtanValue : QI := ⟨((895167787631 : Rat) / 1099511627776), ((895167787633 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3457f120a8cfeed4 : q11EdgeS004G020082P08AtanSeries.lo = N3.frac (3498719727074863306439901458226628160417381685235031737085430665996383006827978547294593760117216635522298869908012813144356401729657188282748678962670641405095) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b7c188d6a49416c : q11EdgeS004G020082P08AtanSeries.hi = N3.frac (3498719727105491967987975649016559246827546244331411354633552229088482772984783512777746733217691852558682267969038782639367886030530659214886206804811904131929) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P08AtanSeries_exact : atser q11EdgeS004G020082P08AtanRatio = q11EdgeS004G020082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G020082P08AtanRatio q11EdgeS004G020082P08AtanDown q11EdgeS004G020082P08AtanUp q11EdgeS004G020082P08AtanH0 q11EdgeS004G020082P08AtanP6 q11EdgeS004G020082P08AtanSeries
    q11EdgeS004G020082P08AtanDown_exact q11EdgeS004G020082P08AtanUp_exact q11EdgeS004G020082P08AtanH0_exact q11EdgeS004G020082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P08AtanDown = N3.frac (124937683205) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G020082P08AtanUp = N3.frac (62468841603) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G020082P08AtanH0 = N3.frac (1781856394787653960103152380594515371621680015564549753000570680755878144314710025419538573262688886410423714413044170372793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e05ca4c0f9a1e565
  have hBridge7 : q11EdgeS004G020082P08AtanP6 = N3.frac (14465097976225792523804057206415706282952108430958782213604344585047716925379118416319695546246686623975281552615689347273750244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b15efd06b50b7788
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (124937683205 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124937683205 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G020082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (124937683205 : Int) * (1781856394787653960103152380594515371621680015564549753000570680755878144314710025419538573262688886410423714413044170372793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (222621009768783323712531361248559151060172304894483186268846297896489093535974512977303807483571507336819747641156305077708058585041565 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanH0) = N3.frac (222621009768783323712531361248559151060172304894483186268846297896489093535974512977303807483571507336819747641156305077708058585041565) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (124937683205 : Int) * (14465097976225792523804057206415706282952108430958782213604344585047716925379118416319695546246686623975281552615689347273750244140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1807235828482984687889088720748862805115798615333937946615888244978348837031532921220331424159017960207134684371379534782381038414732813720703125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanP6) = N3.frac (1807235828482984687889088720748862805115798615333937946615888244978348837031532921220331424159017960207134684371379534782381038414732813720703125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1807235828482984687889088720748862805115798615333937946615888244978348837031532921220331424159017960207134684371379534782381038414732813720703125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1807235828482984687889088720748862805115798615333937946615888244978348837031532921220331424159017960207134684371379534782381038414732813720703125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanP6) / (13 : Rat)) = N3.frac (1807235828482984687889088720748862805115798615333937946615888244978348837031532921220331424159017960207134684371379534782381038414732813720703125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((222621009768783323712531361248559151060172304894483186268846297896489093535974512977303807483571507336819747641156305077708058585041565 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1807235828482984687889088720748862805115798615333937946615888244978348837031532921220331424159017960207134684371379534782381038414732813720703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3498719727074863306439901458226628160417381685235031737085430665996383006827978547294593760117216635522298869908012813144356401729657188282748678962670641405095 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanH0) - ((q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanP6) / (13 : Rat))) = N3.frac (3498719727074863306439901458226628160417381685235031737085430665996383006827978547294593760117216635522298869908012813144356401729657188282748678962670641405095) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((222621009768783323712531361248559151060172304894483186268846297896489093535974512977303807483571507336819747641156305077708058585041565 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1807235828482984687889088720748862805115798615333937946615888244978348837031532921220331424159017960207134684371379534782381038414732813720703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3498719727077368135298178875004042437384339609082922233966283503990392627935518538782719464746028014876183268800859901816895133764865568401991498642487535936345 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanH0) + ((q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanP6) / (13 : Rat))) = N3.frac (3498719727077368135298178875004042437384339609082922233966283503990392627935518538782719464746028014876183268800859901816895133764865568401991498642487535936345) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((62468841603 : Int) * 1099511627776 - (124937683205 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G020082P08AtanUp - q11EdgeS004G020082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3498719727077368135298178875004042437384339609082922233966283503990392627935518538782719464746028014876183268800859901816895133764865568401991498642487535936345 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3498719727105491967987975649016559246827546244331411354633552229088482772984783512777746733217691852558682267969038782639367886030530659214886206804811904131929 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanH0) + ((q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P08AtanUp - q11EdgeS004G020082P08AtanDown)) = N3.frac (3498719727105491967987975649016559246827546244331411354633552229088482772984783512777746733217691852558682267969038782639367886030530659214886206804811904131929) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G020082P08AtanSeries.lo = N3.frac (3498719727074863306439901458226628160417381685235031737085430665996383006827978547294593760117216635522298869908012813144356401729657188282748678962670641405095) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3457f120a8cfeed4
  have hBridge52 : q11EdgeS004G020082P08AtanSeries.hi = N3.frac (3498719727105491967987975649016559246827546244331411354633552229088482772984783512777746733217691852558682267969038782639367886030530659214886206804811904131929) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b7c188d6a49416c
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3498719727074863306439901458226628160417381685235031737085430665996383006827978547294593760117216635522298869908012813144356401729657188282748678962670641405095 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3498719727074863306439901458226628160417381685235031737085430665996383006827978547294593760117216635522298869908012813144356401729657188282748678962670641405095 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanH0) - ((q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanP6) / (13 : Rat))) = q11EdgeS004G020082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3498719727105491967987975649016559246827546244331411354633552229088482772984783512777746733217691852558682267969038782639367886030530659214886206804811904131929 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3498719727105491967987975649016559246827546244331411354633552229088482772984783512777746733217691852558682267969038782639367886030530659214886206804811904131929 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanH0) + ((q11EdgeS004G020082P08AtanDown * q11EdgeS004G020082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P08AtanUp - q11EdgeS004G020082P08AtanDown)) = q11EdgeS004G020082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_df385dd94ef2750d : q11EdgeS004G020082P08AtanShifted.lo = N3.frac (11156735694819324289530272904663643111567919282880901534914245881677326620508997372012569184488885109105730422626380560751472171795516713679235853471257943737084456456934075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9bdccc1f34560cd : q11EdgeS004G020082P08AtanShifted.hi = N3.frac (11156735694833929173477166917043284366885273738469166836282631069971544343102983085082033988361036464240298383347580307616700212269233638564587866027851832186222973698620576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P08AtanShifted_exact : atanS q11EdgeS004G020082P08AtanReduced = q11EdgeS004G020082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G020082P08AtanReduced q11EdgeS004G020082P08AtanRatio q11EdgeS004G020082P08AtanIndex q11EdgeS004G020082P08AtanSeries q11EdgeS004G020082P08AtanShifted
    q11EdgeS004G020082P08AtanIndex_exact q11EdgeS004G020082P08AtanRatio_exact q11EdgeS004G020082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G020082P08AtanSeries.lo = N3.frac (3498719727074863306439901458226628160417381685235031737085430665996383006827978547294593760117216635522298869908012813144356401729657188282748678962670641405095) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3457f120a8cfeed4
  have hBridge9 : q11EdgeS004G020082P08AtanSeries.hi = N3.frac (3498719727105491967987975649016559246827546244331411354633552229088482772984783512777746733217691852558682267969038782639367886030530659214886206804811904131929) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b7c188d6a49416c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3498719727074863306439901458226628160417381685235031737085430665996383006827978547294593760117216635522298869908012813144356401729657188282748678962670641405095 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11156735694819324289530272904663643111567919282880901534914245881677326620508997372012569184488885109105730422626380560751472171795516713679235853471257943737084456456934075859 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G020082P08AtanSeries.lo) = N3.frac (11156735694819324289530272904663643111567919282880901534914245881677326620508997372012569184488885109105730422626380560751472171795516713679235853471257943737084456456934075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3498719727105491967987975649016559246827546244331411354633552229088482772984783512777746733217691852558682267969038782639367886030530659214886206804811904131929 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11156735694833929173477166917043284366885273738469166836282631069971544343102983085082033988361036464240298383347580307616700212269233638564587866027851832186222973698620576301 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G020082P08AtanSeries.hi) = N3.frac (11156735694833929173477166917043284366885273738469166836282631069971544343102983085082033988361036464240298383347580307616700212269233638564587866027851832186222973698620576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G020082P08AtanShifted.lo = N3.frac (11156735694819324289530272904663643111567919282880901534914245881677326620508997372012569184488885109105730422626380560751472171795516713679235853471257943737084456456934075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df385dd94ef2750d
  have hBridge21 : q11EdgeS004G020082P08AtanShifted.hi = N3.frac (11156735694833929173477166917043284366885273738469166836282631069971544343102983085082033988361036464240298383347580307616700212269233638564587866027851832186222973698620576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9bdccc1f34560cd
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11156735694819324289530272904663643111567919282880901534914245881677326620508997372012569184488885109105730422626380560751472171795516713679235853471257943737084456456934075859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11156735694819324289530272904663643111567919282880901534914245881677326620508997372012569184488885109105730422626380560751472171795516713679235853471257943737084456456934075859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G020082P08AtanSeries.lo) = q11EdgeS004G020082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11156735694833929173477166917043284366885273738469166836282631069971544343102983085082033988361036464240298383347580307616700212269233638564587866027851832186222973698620576301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11156735694833929173477166917043284366885273738469166836282631069971544343102983085082033988361036464240298383347580307616700212269233638564587866027851832186222973698620576301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G020082P08AtanSeries.hi) = q11EdgeS004G020082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G020082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7e84c8a8a8accf8d : q11EdgeS004G020082P08AtanPositive.lo = N3.frac (12004637283626567756495801710822114090044159075462759721605151256701072811081718567526571959338850887246378442650272786793529003190498456842515905950763111957261946033525435859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a9b49931d770a7a : q11EdgeS004G020082P08AtanPositive.hi = N3.frac (12004637283641172640516420663168096200628885595997824624879335765477295460396841710433981936640526525043304854025882710038187889007478353427173014167911704171444055037843657261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P08AtanPositive_exact : atanP q11EdgeS004G020082P08AtanMagnitude = q11EdgeS004G020082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G020082P08AtanMagnitude q11EdgeS004G020082P08AtanReduced q11EdgeS004G020082P08AtanShifted q11EdgeS004G020082P08AtanPositive
    q11EdgeS004G020082P08AtanReduced_exact q11EdgeS004G020082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P08AtanMagnitude = N3.frac (4721123894325836527039) (4457155457550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt7 : (1 : Int) * 4457155457550000000000 < (4721123894325836527039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263968436775836527038 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G020082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G020082P08AtanShifted.lo = N3.frac (11156735694819324289530272904663643111567919282880901534914245881677326620508997372012569184488885109105730422626380560751472171795516713679235853471257943737084456456934075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df385dd94ef2750d
  have hBridge24 : q11EdgeS004G020082P08AtanShifted.hi = N3.frac (11156735694833929173477166917043284366885273738469166836282631069971544343102983085082033988361036464240298383347580307616700212269233638564587866027851832186222973698620576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9bdccc1f34560cd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11156735694833929173477166917043284366885273738469166836282631069971544343102983085082033988361036464240298383347580307616700212269233638564587866027851832186222973698620576301 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12004637283626567756495801710822114090044159075462759721605151256701072811081718567526571959338850887246378442650272786793529003190498456842515905950763111957261946033525435859 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P08AtanShifted.hi) = N3.frac (12004637283626567756495801710822114090044159075462759721605151256701072811081718567526571959338850887246378442650272786793529003190498456842515905950763111957261946033525435859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11156735694819324289530272904663643111567919282880901534914245881677326620508997372012569184488885109105730422626380560751472171795516713679235853471257943737084456456934075859 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12004637283641172640516420663168096200628885595997824624879335765477295460396841710433981936640526525043304854025882710038187889007478353427173014167911704171444055037843657261 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P08AtanShifted.lo) = N3.frac (12004637283641172640516420663168096200628885595997824624879335765477295460396841710433981936640526525043304854025882710038187889007478353427173014167911704171444055037843657261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G020082P08AtanPositive.lo = N3.frac (12004637283626567756495801710822114090044159075462759721605151256701072811081718567526571959338850887246378442650272786793529003190498456842515905950763111957261946033525435859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e84c8a8a8accf8d
  have hBridge46 : q11EdgeS004G020082P08AtanPositive.hi = N3.frac (12004637283641172640516420663168096200628885595997824624879335765477295460396841710433981936640526525043304854025882710038187889007478353427173014167911704171444055037843657261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a9b49931d770a7a
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (12004637283626567756495801710822114090044159075462759721605151256701072811081718567526571959338850887246378442650272786793529003190498456842515905950763111957261946033525435859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12004637283626567756495801710822114090044159075462759721605151256701072811081718567526571959338850887246378442650272786793529003190498456842515905950763111957261946033525435859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P08AtanShifted.hi) = q11EdgeS004G020082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (12004637283641172640516420663168096200628885595997824624879335765477295460396841710433981936640526525043304854025882710038187889007478353427173014167911704171444055037843657261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12004637283641172640516420663168096200628885595997824624879335765477295460396841710433981936640526525043304854025882710038187889007478353427173014167911704171444055037843657261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P08AtanShifted.lo) = q11EdgeS004G020082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G020082P08AtanValue_exact : atanI q11EdgeS004G020082P08AtanArgument = q11EdgeS004G020082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G020082P08AtanArgument q11EdgeS004G020082P08AtanMagnitude q11EdgeS004G020082P08AtanPositive q11EdgeS004G020082P08AtanValue
    q11EdgeS004G020082P08AtanMagnitude_exact q11EdgeS004G020082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P08AtanArgument = N3.frac (4721123894325836527039) (4457155457550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt7 : (0 : Int) * 4457155457550000000000 ≤ (4721123894325836527039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4721123894325836527039 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G020082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P08AtanPositive.lo = N3.frac (12004637283626567756495801710822114090044159075462759721605151256701072811081718567526571959338850887246378442650272786793529003190498456842515905950763111957261946033525435859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e84c8a8a8accf8d
  have hBridge10 : q11EdgeS004G020082P08AtanPositive.hi = N3.frac (12004637283641172640516420663168096200628885595997824624879335765477295460396841710433981936640526525043304854025882710038187889007478353427173014167911704171444055037843657261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a9b49931d770a7a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (895167787631 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (12004637283626567756495801710822114090044159075462759721605151256701072811081718567526571959338850887246378442650272786793529003190498456842515905950763111957261946033525435859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1179503236290465224419227936856583875243201930674863414315043561585112005523142544809275236086711661550665955887457412737110978799134549300204140438122475343018649228970819584 rfl
  have hInt13 : (12004637283626567756495801710822114090044159075462759721605151256701072811081718567526571959338850887246378442650272786793529003190498456842515905950763111957261946033525435859 : Int) * 1099511627776 < ((895167787631 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13565484756977705829055185052503336505916662165726121929912442406003922680381713987662414894795323614335503112765136927123908153311806203708514212088221716656981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G020082P08AtanPositive.lo) = N3.frac (895167787631) 1099511627776 := root129_rdn_cert (895167787631 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((895167787633 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (12004637283641172640516420663168096200628885595997824624879335765477295460396841710433981936640526525043304854025882710038187889007478353427173014167911704171444055037843657261 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2492755046012730011911379289885359251389240119080479353595080467066335751633699407486177831666225486947566938788174115366177560752673838937519690593988987177612876039151681535 rfl
  have hInt17 : (12004637283641172640516420663168096200628885595997824624879335765477295460396841710433981936640526525043304854025882710038187889007478353427173014167911704171444055037843657261 : Int) * 1099511627776 ≤ (895167787633 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12252232947255441041563033699474561129770623977320505990632405500522698934271157124985512299215809788938602129864420224494841571358266914071198661932355204822387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G020082P08AtanPositive.hi) = N3.frac (895167787633) 1099511627776 := root129_rup_cert (895167787633 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G020082P08AtanValue.lo = N3.frac (895167787631) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G020082P08AtanValue.hi = N3.frac (895167787633) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (895167787631 : Int) * 1099511627776 = (895167787631 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G020082P08AtanPositive.lo) = q11EdgeS004G020082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (895167787633 : Int) * 1099511627776 = (895167787633 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G020082P08AtanPositive.hi) = q11EdgeS004G020082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G020082P08 : EV := ⟨⟨((-100274562251 : Rat) / 1099511627776), ((-50137281123 : Rat) / 549755813888)⟩, ⟨((66052254157 : Rat) / 549755813888), ((132104508317 : Rat) / 1099511627776)⟩, ⟨((895167787631 : Rat) / 1099511627776), ((895167787633 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G020082P08AtU_exact : edge q11EdgeS004G020082P08U q11EdgeS004G020082Y = q11EdgeS004G020082P08 := by
  refine q11Edge082_exact q11EdgeS004G020082P08U q11EdgeS004G020082Y q11EdgeS004G020082P08LogArgument q11EdgeS004G020082P08AtanArgument q11EdgeS004G020082P08LogValue q11EdgeS004G020082P08AtanValue q11EdgeS004G020082P08
    q11EdgeS004G020082P08LogArgument_exact q11EdgeS004G020082P08AtanArgument_exact q11EdgeS004G020082P08LogValue_exact q11EdgeS004G020082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P08U = N3.frac (4721123894325836527039) (5757660409708729805000) := rfl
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
  have hInt18 : (0 : Int) * 5757660409708729805000 ≤ (4721123894325836527039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4721123894325836527039 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G020082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1151532081941745961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151532081941745960 rfl
  have hInt22 : (0 : Int) * 1151532081941745961 ≤ (891431091510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891431091510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G020082P08LogValue.lo = N3.frac (66052254157) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G020082P08LogValue.hi = N3.frac (132104508317) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (66052254157 : Int) * (549755813888 : Int) = (66052254157 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P08LogValue.lo) = N3.frac (66052254157) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (132104508317 : Int) * (1099511627776 : Int) = (132104508317 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P08LogValue.hi) = N3.frac (132104508317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G020082P08AtanValue.lo = N3.frac (895167787631) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G020082P08AtanValue.hi = N3.frac (895167787633) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((66052254157 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-483703559731 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P08LogValue.lo) - (1 : Rat)) = N3.frac (-483703559731) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3165307284630138290966458531840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4721123894325836527039 : Int) * (-483703559731 : Int) * (3165307284630138290966458531840000 : Int) = (-2283624433616488600533150533066509 : Int) * 5757660409708729805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2283624433616488600533150533066509) (3165307284630138290966458531840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (891431091510000000 : Int) * (895167787631 : Int) * (9891585264469182159270182912 : Int) = (6234221859472610993068828125 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G020082Y * q11EdgeS004G020082P08AtanValue.lo) = N3.frac (6234221859472610993068828125) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3165307284630138290966458531840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3165307284630138290966458531840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2283624433616488600533150533066509 : Int) * 9891585264469182159270182912 + (6234221859472610993068828125 : Int) * 3165307284630138290966458531840000) * (3165307284630138290966458531840000 : Int) = (-288673438585253082751125533066509 : Int) * 3165307284630138290966458531840000 * 9891585264469182159270182912 := rfl
  have hBridge57 : ((q11EdgeS004G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P08AtanValue.lo)) = N3.frac (-288673438585253082751125533066509) (3165307284630138290966458531840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((132104508317 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-967407119459 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P08LogValue.hi) - (1 : Rat)) = N3.frac (-967407119459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4721123894325836527039 : Int) * (-967407119459 : Int) * (6330614569260276581932917063680000 : Int) = (-4567248867218813829383323556551901 : Int) * 5757660409708729805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P08LogValue.hi) - (1 : Rat))) = N3.frac (-4567248867218813829383323556551901) (6330614569260276581932917063680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (891431091510000000 : Int) * (895167787633 : Int) * (9891585264469182159270182912 : Int) = (6234221859486539603873671875 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G020082Y * q11EdgeS004G020082P08AtanValue.hi) = N3.frac (6234221859486539603873671875) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4567248867218813829383323556551901 : Int) * 9891585264469182159270182912 + (6234221859486539603873671875 : Int) * 6330614569260276581932917063680000) * (6330614569260276581932917063680000 : Int) = (-577346877147428482904173556551901 : Int) * 6330614569260276581932917063680000 * 9891585264469182159270182912 := rfl
  have hBridge77 : ((q11EdgeS004G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P08AtanValue.hi)) = N3.frac (-577346877147428482904173556551901) (6330614569260276581932917063680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3165307284630138290966458531840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-100274562251 : Int) * 3165307284630138290966458531840000 ≤ (-288673438585253082751125533066509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1621794003642833845927122112086016 rfl
  have hInt80 : (-288673438585253082751125533066509 : Int) * 1099511627776 < ((-100274562251 : Int)+1) * 3165307284630138290966458531840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1543513280987304445039336419753983 rfl
  have hBridge81 : (rdn ((q11EdgeS004G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P08AtanValue.lo))) = N3.frac (-100274562251) 1099511627776 := root129_rdn_cert (-100274562251 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6330614569260276581932917063680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-100274562246 : Int)-1) * 6330614569260276581932917063680000 < (-577346877147428482904173556551901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3295310088954632691872764551757823 rfl
  have hInt84 : (-577346877147428482904173556551901 : Int) * 1099511627776 ≤ (-100274562246 : Int) * 6330614569260276581932917063680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3035304480305643890060152511922176 rfl
  have hBridge85 : (rup ((q11EdgeS004G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P08AtanValue.hi))) = N3.frac (-100274562246) 1099511627776 := root129_rup_cert (-100274562246 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G020082P08.g.lo = N3.frac (-100274562251) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-100274562251 : Int) * 1099511627776 = (-100274562251 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P08AtanValue.lo))) = q11EdgeS004G020082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G020082P08.g.hi = N3.frac (-50137281123) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-100274562246 : Int) * 549755813888 = (-50137281123 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P08AtanValue.hi))) = q11EdgeS004G020082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G020082P08.l.lo = N3.frac (66052254157) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (66052254157 : Int) * 549755813888 = (66052254157 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P08LogValue.lo) = q11EdgeS004G020082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G020082P08.l.hi = N3.frac (132104508317) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (132104508317 : Int) * 1099511627776 = (132104508317 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P08LogValue.hi) = q11EdgeS004G020082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G020082P08.a.lo = N3.frac (895167787631) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (895167787631 : Int) * 1099511627776 = (895167787631 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G020082P08AtanValue.lo = q11EdgeS004G020082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G020082P08.a.hi = N3.frac (895167787633) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (895167787633 : Int) * 1099511627776 = (895167787633 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G020082P08AtanValue.hi = q11EdgeS004G020082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G020082P08_exact : edge (q11EdgeS004G020082X - pinnedEdge 8) q11EdgeS004G020082Y = q11EdgeS004G020082P08 := by
  rw [q11EdgeS004G020082P08U_exact]
  exact q11EdgeS004G020082P08AtU_exact

end Li2Lean.P0.Q11Data
end
