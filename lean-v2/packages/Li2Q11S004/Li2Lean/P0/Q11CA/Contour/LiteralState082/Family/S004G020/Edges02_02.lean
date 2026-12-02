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
def q11EdgeS004G020082P02U : Rat := ((9039369201607383880789 : Rat) / 5757660409708729805000)
def q11EdgeS004G020082P02LogArgument : Rat := ((101576430335735862543747299537820306163262521 : Rat) / 33150653393527298359355878426495338025000000)
def q11EdgeS004G020082P02AtanArgument : Rat := ((9039369201607383880789 : Rat) / 4457155457550000000000)
theorem q11EdgeS004G020082P02U_exact : q11EdgeS004G020082X - pinnedEdge 2 = q11EdgeS004G020082P02U := by
  have hBridge1 : q11EdgeS004G020082X = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11918199406461748783289 : Int) * 32 - (16 : Int) * 5757660409708729805000) * (5757660409708729805000 : Int) = (9039369201607383880789 : Int) * 5757660409708729805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G020082X - pinnedEdge 2) = N3.frac (9039369201607383880789) (5757660409708729805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G020082P02U = N3.frac (9039369201607383880789) (5757660409708729805000) := rfl
  have hInt9 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9039369201607383880789 : Int) * 5757660409708729805000 = (9039369201607383880789 : Int) * 5757660409708729805000 := rfl
  have hBridge12 : (q11EdgeS004G020082X - pinnedEdge 2) = q11EdgeS004G020082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G020082P02LogArgument_exact : q11EdgeS004G020082P02U ^ 2 + q11EdgeS004G020082Y ^ 2 = q11EdgeS004G020082P02LogArgument := by
  have hBridge1 : q11EdgeS004G020082P02U = N3.frac (9039369201607383880789) (5757660409708729805000) := rfl
  have hInt2 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9039369201607383880789 : Int) * (9039369201607383880789 : Int) * (33150653393527298359355878426495338025000000 : Int) = (81710195562968112691744799537820306163262521 : Int) * 5757660409708729805000 * 5757660409708729805000 := rfl
  have hBridge6 : (q11EdgeS004G020082P02U * q11EdgeS004G020082P02U) = N3.frac (81710195562968112691744799537820306163262521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P02U ^ 2) = (q11EdgeS004G020082P02U * q11EdgeS004G020082P02U) := pow_two q11EdgeS004G020082P02U
  have hBridge8 : (q11EdgeS004G020082P02U ^ 2) = N3.frac (81710195562968112691744799537820306163262521) (33150653393527298359355878426495338025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((81710195562968112691744799537820306163262521 : Int) * 1326026135741091934374235137059813521 + (794649390910709994080100000000000000 : Int) * 33150653393527298359355878426495338025000000) * (33150653393527298359355878426495338025000000 : Int) = (101576430335735862543747299537820306163262521 : Int) * 33150653393527298359355878426495338025000000 * 1326026135741091934374235137059813521 := rfl
  have hBridge21 : ((q11EdgeS004G020082P02U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = N3.frac (101576430335735862543747299537820306163262521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G020082P02LogArgument = N3.frac (101576430335735862543747299537820306163262521) (33150653393527298359355878426495338025000000) := rfl
  have hInt23 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101576430335735862543747299537820306163262521 : Int) * 33150653393527298359355878426495338025000000 = (101576430335735862543747299537820306163262521 : Int) * 33150653393527298359355878426495338025000000 := rfl
  have hBridge26 : ((q11EdgeS004G020082P02U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = q11EdgeS004G020082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G020082P02AtanArgument_exact : q11EdgeS004G020082P02U / q11EdgeS004G020082Y = q11EdgeS004G020082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G020082P02U = N3.frac (9039369201607383880789) (5757660409708729805000) := rfl
  have hBridge2 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891431091510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9039369201607383880789 : Int) * 1151532081941745961 * (4457155457550000000000 : Int) = (9039369201607383880789 : Int) * 5757660409708729805000 * (891431091510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G020082P02U / q11EdgeS004G020082Y) = N3.frac (9039369201607383880789) (4457155457550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G020082P02AtanArgument = N3.frac (9039369201607383880789) (4457155457550000000000) := rfl
  have hInt10 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9039369201607383880789 : Int) * 4457155457550000000000 = (9039369201607383880789 : Int) * 4457155457550000000000 := rfl
  have hBridge13 : (q11EdgeS004G020082P02U / q11EdgeS004G020082Y) = q11EdgeS004G020082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G020082P02LogK : Int := 2
def q11EdgeS004G020082P02LogDown : Rat := ((842249358831 : Rat) / 1099511627776)
def q11EdgeS004G020082P02LogUp : Rat := ((52640584927 : Rat) / 68719476736)
def q11EdgeS004G020082P02LogY : Rat := ((-257262268945 : Rat) / 1941760986607)
theorem q11EdgeS004G020082P02LogK_exact : logRed q11EdgeS004G020082P02LogArgument = q11EdgeS004G020082P02LogK := by
  have hBridge1 : q11EdgeS004G020082P02LogArgument = N3.frac (101576430335735862543747299537820306163262521) (33150653393527298359355878426495338025000000) := rfl
  have hInt2 : (33150653393527298359355878426495338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3893920393080626627471045694225885835560119 : Int) * 101576430335735862543747299537820306163262521 + (11931304304785837185871938901748701673654739 : Int) * 33150653393527298359355878426495338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G020082P02LogArgument.num = (101576430335735862543747299537820306163262521 : Int) ∧ q11EdgeS004G020082P02LogArgument.den = (33150653393527298359355878426495338025000000 : Nat) := N3.canonical hInt2 (-3893920393080626627471045694225885835560119) (11931304304785837185871938901748701673654739) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 101576430335735862543747299537820306163262521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (101576430335735862543747299537820306163262521 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 101576430335735862543747299537820306163262521 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (101576430335735862543747299537820306163262521 : Int) * 1 * (132602613574109193437423513705981352100000000 : Int) = (101576430335735862543747299537820306163262521 : Int) * 33150653393527298359355878426495338025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G020082P02LogArgument / pow2z (2 : Int)) = N3.frac (101576430335735862543747299537820306163262521) (132602613574109193437423513705981352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (101576430335735862543747299537820306163262521 : Int) * 3 ≤ (4 : Int) * 132602613574109193437423513705981352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225681163289229186118452156210464489910212437 rfl
  have hBridge42 : (q11EdgeS004G020082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (132602613574109193437423513705981352100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132602613574109193437423513705981352099999999 rfl
  have hInt45 : (2 : Int) * 132602613574109193437423513705981352100000000 ≤ (101576430335735862543747299537820306163262521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39524063858989200756394871201498214289787563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G020082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G020082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G020082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 101576430335735862543747299537820306163262521 : Int) - (Nat.log2 33150653393527298359355878426495338025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G020082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G020082P02LogDown_exact : rdn (q11EdgeS004G020082P02LogArgument / pow2z q11EdgeS004G020082P02LogK) = q11EdgeS004G020082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G020082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P02LogArgument = N3.frac (101576430335735862543747299537820306163262521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (132602613574109193437423513705981352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101576430335735862543747299537820306163262521 : Int) * 1 * (132602613574109193437423513705981352100000000 : Int) = (101576430335735862543747299537820306163262521 : Int) * 33150653393527298359355878426495338025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P02LogArgument / pow2z q11EdgeS004G020082P02LogK) = N3.frac (101576430335735862543747299537820306163262521) (132602613574109193437423513705981352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (132602613574109193437423513705981352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (842249358831 : Int) * 132602613574109193437423513705981352100000000 ≤ (101576430335735862543747299537820306163262521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12078933602473986167122848688004280423383296 rfl
  have hInt18 : (101576430335735862543747299537820306163262521 : Int) * 1099511627776 < ((842249358831 : Int)+1) * 132602613574109193437423513705981352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120523679971635207270300665017977071676616703 rfl
  have hBridge19 : (rdn (q11EdgeS004G020082P02LogArgument / pow2z q11EdgeS004G020082P02LogK)) = N3.frac (842249358831) 1099511627776 := root129_rdn_cert (842249358831 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P02LogDown = N3.frac (842249358831) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (842249358831 : Int) * 1099511627776 = (842249358831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G020082P02LogArgument / pow2z q11EdgeS004G020082P02LogK)) = q11EdgeS004G020082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P02LogUp_exact : rup (q11EdgeS004G020082P02LogArgument / pow2z q11EdgeS004G020082P02LogK) = q11EdgeS004G020082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G020082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P02LogArgument = N3.frac (101576430335735862543747299537820306163262521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (132602613574109193437423513705981352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101576430335735862543747299537820306163262521 : Int) * 1 * (132602613574109193437423513705981352100000000 : Int) = (101576430335735862543747299537820306163262521 : Int) * 33150653393527298359355878426495338025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P02LogArgument / pow2z q11EdgeS004G020082P02LogK) = N3.frac (101576430335735862543747299537820306163262521) (132602613574109193437423513705981352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (132602613574109193437423513705981352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((842249358832 : Int)-1) * 132602613574109193437423513705981352100000000 < (101576430335735862543747299537820306163262521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12078933602473986167122848688004280423383295 rfl
  have hInt18 : (101576430335735862543747299537820306163262521 : Int) * 1099511627776 ≤ (842249358832 : Int) * 132602613574109193437423513705981352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120523679971635207270300665017977071676616704 rfl
  have hBridge19 : (rup (q11EdgeS004G020082P02LogArgument / pow2z q11EdgeS004G020082P02LogK)) = N3.frac (842249358832) 1099511627776 := root129_rup_cert (842249358832 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P02LogUp = N3.frac (52640584927) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (842249358832 : Int) * 68719476736 = (52640584927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G020082P02LogArgument / pow2z q11EdgeS004G020082P02LogK)) = q11EdgeS004G020082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P02LogY_exact : logCoordinate q11EdgeS004G020082P02LogDown = q11EdgeS004G020082P02LogY := by
  have hBridge1 : q11EdgeS004G020082P02LogDown = N3.frac (842249358831) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((842249358831 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-257262268945 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G020082P02LogDown - (1 : Rat)) = N3.frac (-257262268945) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((842249358831 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1941760986607 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G020082P02LogDown + (1 : Rat)) = N3.frac (1941760986607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-257262268945 : Int) * 1099511627776 * (1941760986607 : Int) = (-257262268945 : Int) * 1099511627776 * (1941760986607 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G020082P02LogDown - (1 : Rat)) / (q11EdgeS004G020082P02LogDown + (1 : Rat))) = N3.frac (-257262268945) (1941760986607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G020082P02LogDown = ((q11EdgeS004G020082P02LogDown - (1 : Rat)) / (q11EdgeS004G020082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G020082P02LogDown = N3.frac (-257262268945) (1941760986607) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G020082P02LogY = N3.frac (-257262268945) (1941760986607) := rfl
  have hInt23 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-257262268945 : Int) * 1941760986607 = (-257262268945 : Int) * 1941760986607 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G020082P02LogDown = q11EdgeS004G020082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G020082P02LogH0 : Rat := ((48290189682702510025435298947306703544441334162453558694200263021369683441440810729596531245831016186760551481093197521924212 : Rat) / 48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687)
def q11EdgeS004G020082P02LogH1 : Rat := ((4289365742478850342968291228642694307831004271810507484985933142227935004532348463670503197882300981 : Rat) / 12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663)
def q11EdgeS004G020082P02LogH2 : Rat := ((3419802537609042066556639610570507494138135331472140211849531433010614894112 : Rat) / 16884382432099517031799759335467408234931527578196336468943593308879633977435)
def q11EdgeS004G020082P02LogH3 : Rat := ((129717551818767267175021351496330974445543542464109 : Rat) / 895619692002523400191228759427215681444642192228863)
def q11EdgeS004G020082P02LogH4 : Rat := ((3824586172309405088164924 : Rat) / 33933921561980910300352041)
def q11EdgeS004G020082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P02LogP1 : Rat := ((66183875022729511413025 : Rat) / 3770435729108990033372449)
def q11EdgeS004G020082P02LogP2 : Rat := ((4380305313024279284858070632824833732139650625 : Rat) / 14216185587341641272876646975035169546740352257601)
def q11EdgeS004G020082P02LogP3 : Rat := ((289905579398596971759055340688156294139787762018988069634073574390625 : Rat) / 53601214070157196926348442334817168999782627232369322123630454948824234849)
def q11EdgeS004G020082P02LogP4 : Rat := ((19187074635308729329919883971457002128374973913089748888714633133781314916409267297062890625 : Rat) / 202099932653740206047903364270097027817003482247826882770129093348082596636057925903626897462275201)
def q11EdgeS004G020082P02LogP5 : Rat := ((1269874949715056360286063613730238360077218919807143489986438281804211388199874614697414335144140740522134775390625 : Rat) / 762004806928182736771337570630816513232881259278634206807909923593111231958807426923159122245832836300037453744998569337249)
def q11EdgeS004G020082P02LogP6 : Rat := ((84045244966436212929790719965973578605688275235079815806384113125715279718935570451405562045026771290740392027760938646753455840087890625 : Rat) / 2873090149794817857100722472872824777341397227036748824341051906261117606173534093577827453400792915894997426500490334915063497436411528790306052801)
theorem q11EdgeS004G020082P02LogH6_exact : hsum (q11EdgeS004G020082P02LogY ^ 2) 6 0 = q11EdgeS004G020082P02LogH6 := by
  have hBridge1 : q11EdgeS004G020082P02LogY = N3.frac (-257262268945) (1941760986607) := rfl
  have hInt2 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-257262268945 : Int) * (-257262268945 : Int) * (3770435729108990033372449 : Int) = (66183875022729511413025 : Int) * 1941760986607 * 1941760986607 := rfl
  have hBridge6 : (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) = N3.frac (66183875022729511413025) (3770435729108990033372449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P02LogY ^ 2) = (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) := pow_two q11EdgeS004G020082P02LogY
  have hBridge8 : (q11EdgeS004G020082P02LogY ^ 2) = N3.frac (66183875022729511413025) (3770435729108990033372449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G020082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G020082P02LogH5_exact : hsum (q11EdgeS004G020082P02LogY ^ 2) 5 1 = q11EdgeS004G020082P02LogH5 := by
  have hBridge1 : q11EdgeS004G020082P02LogY = N3.frac (-257262268945) (1941760986607) := rfl
  have hInt2 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-257262268945 : Int) * (-257262268945 : Int) * (3770435729108990033372449 : Int) = (66183875022729511413025 : Int) * 1941760986607 * 1941760986607 := rfl
  have hBridge6 : (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) = N3.frac (66183875022729511413025) (3770435729108990033372449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P02LogY ^ 2) = (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) := pow_two q11EdgeS004G020082P02LogY
  have hBridge8 : (q11EdgeS004G020082P02LogY ^ 2) = N3.frac (66183875022729511413025) (3770435729108990033372449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (66183875022729511413025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3770435729108990033372449 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH6)) = q11EdgeS004G020082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P02LogY ^ 2) 5 0 q11EdgeS004G020082P02LogH6 q11EdgeS004G020082P02LogH5 q11EdgeS004G020082P02LogH6_exact hBridge32
theorem q11EdgeS004G020082P02LogH4_exact : hsum (q11EdgeS004G020082P02LogY ^ 2) 4 2 = q11EdgeS004G020082P02LogH4 := by
  have hBridge1 : q11EdgeS004G020082P02LogY = N3.frac (-257262268945) (1941760986607) := rfl
  have hInt2 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-257262268945 : Int) * (-257262268945 : Int) * (3770435729108990033372449 : Int) = (66183875022729511413025 : Int) * 1941760986607 * 1941760986607 := rfl
  have hBridge6 : (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) = N3.frac (66183875022729511413025) (3770435729108990033372449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P02LogY ^ 2) = (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) := pow_two q11EdgeS004G020082P02LogY
  have hBridge8 : (q11EdgeS004G020082P02LogY ^ 2) = N3.frac (66183875022729511413025) (3770435729108990033372449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P02LogH4 = N3.frac (3824586172309405088164924) (33933921561980910300352041) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (66183875022729511413025 : Int) * (1 : Int) * (3770435729108990033372449 : Int) = (6016715911157228310275 : Int) * 3770435729108990033372449 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH5) = N3.frac (6016715911157228310275) (3770435729108990033372449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33933921561980910300352041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3770435729108990033372449 + (6016715911157228310275 : Int) * 9) * (33933921561980910300352041 : Int) = (3824586172309405088164924 : Int) * 9 * 3770435729108990033372449 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH5)) = N3.frac (3824586172309405088164924) (33933921561980910300352041) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33933921561980910300352041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33933921561980910300352041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3824586172309405088164924 : Int) * 33933921561980910300352041 = (3824586172309405088164924 : Int) * 33933921561980910300352041 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH5)) = q11EdgeS004G020082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P02LogY ^ 2) 4 1 q11EdgeS004G020082P02LogH5 q11EdgeS004G020082P02LogH4 q11EdgeS004G020082P02LogH5_exact hBridge32
theorem q11EdgeS004G020082P02LogH3_exact : hsum (q11EdgeS004G020082P02LogY ^ 2) 3 3 = q11EdgeS004G020082P02LogH3 := by
  have hBridge1 : q11EdgeS004G020082P02LogY = N3.frac (-257262268945) (1941760986607) := rfl
  have hInt2 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-257262268945 : Int) * (-257262268945 : Int) * (3770435729108990033372449 : Int) = (66183875022729511413025 : Int) * 1941760986607 * 1941760986607 := rfl
  have hBridge6 : (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) = N3.frac (66183875022729511413025) (3770435729108990033372449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P02LogY ^ 2) = (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) := pow_two q11EdgeS004G020082P02LogY
  have hBridge8 : (q11EdgeS004G020082P02LogY ^ 2) = N3.frac (66183875022729511413025) (3770435729108990033372449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P02LogH3 = N3.frac (129717551818767267175021351496330974445543542464109) (895619692002523400191228759427215681444642192228863) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P02LogH4 = N3.frac (3824586172309405088164924) (33933921561980910300352041) := rfl
  have hInt19 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33933921561980910300352041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127945670286074771455889822775316525920663170318409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (66183875022729511413025 : Int) * (3824586172309405088164924 : Int) * (127945670286074771455889822775316525920663170318409 : Int) = (253125933241785102733075531573492646411481735100 : Int) * 3770435729108990033372449 * 33933921561980910300352041 := rfl
  have hBridge23 : ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH4) = N3.frac (253125933241785102733075531573492646411481735100) (127945670286074771455889822775316525920663170318409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127945670286074771455889822775316525920663170318409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (895619692002523400191228759427215681444642192228863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127945670286074771455889822775316525920663170318409 + (253125933241785102733075531573492646411481735100 : Int) * 7) * (895619692002523400191228759427215681444642192228863 : Int) = (129717551818767267175021351496330974445543542464109 : Int) * 7 * 127945670286074771455889822775316525920663170318409 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH4)) = N3.frac (129717551818767267175021351496330974445543542464109) (895619692002523400191228759427215681444642192228863) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (895619692002523400191228759427215681444642192228863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (895619692002523400191228759427215681444642192228863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129717551818767267175021351496330974445543542464109 : Int) * 895619692002523400191228759427215681444642192228863 = (129717551818767267175021351496330974445543542464109 : Int) * 895619692002523400191228759427215681444642192228863 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH4)) = q11EdgeS004G020082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P02LogY ^ 2) 3 2 q11EdgeS004G020082P02LogH4 q11EdgeS004G020082P02LogH3 q11EdgeS004G020082P02LogH4_exact hBridge32
theorem q11EdgeS004G020082P02LogH2_exact : hsum (q11EdgeS004G020082P02LogY ^ 2) 2 4 = q11EdgeS004G020082P02LogH2 := by
  have hBridge1 : q11EdgeS004G020082P02LogY = N3.frac (-257262268945) (1941760986607) := rfl
  have hInt2 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-257262268945 : Int) * (-257262268945 : Int) * (3770435729108990033372449 : Int) = (66183875022729511413025 : Int) * 1941760986607 * 1941760986607 := rfl
  have hBridge6 : (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) = N3.frac (66183875022729511413025) (3770435729108990033372449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P02LogY ^ 2) = (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) := pow_two q11EdgeS004G020082P02LogY
  have hBridge8 : (q11EdgeS004G020082P02LogY ^ 2) = N3.frac (66183875022729511413025) (3770435729108990033372449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P02LogH2 = N3.frac (3419802537609042066556639610570507494138135331472140211849531433010614894112) (16884382432099517031799759335467408234931527578196336468943593308879633977435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P02LogH3 = N3.frac (129717551818767267175021351496330974445543542464109) (895619692002523400191228759427215681444642192228863) := rfl
  have hInt19 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (895619692002523400191228759427215681444642192228863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3376876486419903406359951867093481646986305515639267293788718661775926795487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (66183875022729511413025 : Int) * (129717551818767267175021351496330974445543542464109 : Int) * (3376876486419903406359951867093481646986305515639267293788718661775926795487 : Int) = (8585210237827732039337548695405169430365963166574583612162554246937619725 : Int) * 3770435729108990033372449 * 895619692002523400191228759427215681444642192228863 := rfl
  have hBridge23 : ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH3) = N3.frac (8585210237827732039337548695405169430365963166574583612162554246937619725) (3376876486419903406359951867093481646986305515639267293788718661775926795487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3376876486419903406359951867093481646986305515639267293788718661775926795487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16884382432099517031799759335467408234931527578196336468943593308879633977435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3376876486419903406359951867093481646986305515639267293788718661775926795487 + (8585210237827732039337548695405169430365963166574583612162554246937619725 : Int) * 5) * (16884382432099517031799759335467408234931527578196336468943593308879633977435 : Int) = (3419802537609042066556639610570507494138135331472140211849531433010614894112 : Int) * 5 * 3376876486419903406359951867093481646986305515639267293788718661775926795487 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH3)) = N3.frac (3419802537609042066556639610570507494138135331472140211849531433010614894112) (16884382432099517031799759335467408234931527578196336468943593308879633977435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16884382432099517031799759335467408234931527578196336468943593308879633977435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16884382432099517031799759335467408234931527578196336468943593308879633977435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3419802537609042066556639610570507494138135331472140211849531433010614894112 : Int) * 16884382432099517031799759335467408234931527578196336468943593308879633977435 = (3419802537609042066556639610570507494138135331472140211849531433010614894112 : Int) * 16884382432099517031799759335467408234931527578196336468943593308879633977435 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH3)) = q11EdgeS004G020082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P02LogY ^ 2) 2 3 q11EdgeS004G020082P02LogH3 q11EdgeS004G020082P02LogH2 q11EdgeS004G020082P02LogH3_exact hBridge32
theorem q11EdgeS004G020082P02LogH1_exact : hsum (q11EdgeS004G020082P02LogY ^ 2) 1 5 = q11EdgeS004G020082P02LogH1 := by
  have hBridge1 : q11EdgeS004G020082P02LogY = N3.frac (-257262268945) (1941760986607) := rfl
  have hInt2 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-257262268945 : Int) * (-257262268945 : Int) * (3770435729108990033372449 : Int) = (66183875022729511413025 : Int) * 1941760986607 * 1941760986607 := rfl
  have hBridge6 : (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) = N3.frac (66183875022729511413025) (3770435729108990033372449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P02LogY ^ 2) = (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) := pow_two q11EdgeS004G020082P02LogY
  have hBridge8 : (q11EdgeS004G020082P02LogY ^ 2) = N3.frac (66183875022729511413025) (3770435729108990033372449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P02LogH1 = N3.frac (4289365742478850342968291228642694307831004271810507484985933142227935004532348463670503197882300981) (12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P02LogH2 = N3.frac (3419802537609042066556639610570507494138135331472140211849531433010614894112) (16884382432099517031799759335467408234931527578196336468943593308879633977435) := rfl
  have hInt19 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16884382432099517031799759335467408234931527578196336468943593308879633977435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (66183875022729511413025 : Int) * (3419802537609042066556639610570507494138135331472140211849531433010614894112 : Int) * (12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663 : Int) = (45267156750306015962320578970656723673931144606142946813222181918200475175132019694338351174521760 : Int) * 3770435729108990033372449 * 16884382432099517031799759335467408234931527578196336468943593308879633977435 := rfl
  have hBridge23 : ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH2) = N3.frac (45267156750306015962320578970656723673931144606142946813222181918200475175132019694338351174521760) (12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663 + (45267156750306015962320578970656723673931144606142946813222181918200475175132019694338351174521760 : Int) * 3) * (12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663 : Int) = (4289365742478850342968291228642694307831004271810507484985933142227935004532348463670503197882300981 : Int) * 3 * 12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH2)) = N3.frac (4289365742478850342968291228642694307831004271810507484985933142227935004532348463670503197882300981) (12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4289365742478850342968291228642694307831004271810507484985933142227935004532348463670503197882300981 : Int) * 12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663 = (4289365742478850342968291228642694307831004271810507484985933142227935004532348463670503197882300981 : Int) * 12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH2)) = q11EdgeS004G020082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P02LogY ^ 2) 1 4 q11EdgeS004G020082P02LogH2 q11EdgeS004G020082P02LogH1 q11EdgeS004G020082P02LogH2_exact hBridge32
theorem q11EdgeS004G020082P02LogH0_exact : hsum (q11EdgeS004G020082P02LogY ^ 2) 0 6 = q11EdgeS004G020082P02LogH0 := by
  have hBridge1 : q11EdgeS004G020082P02LogY = N3.frac (-257262268945) (1941760986607) := rfl
  have hInt2 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-257262268945 : Int) * (-257262268945 : Int) * (3770435729108990033372449 : Int) = (66183875022729511413025 : Int) * 1941760986607 * 1941760986607 := rfl
  have hBridge6 : (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) = N3.frac (66183875022729511413025) (3770435729108990033372449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P02LogY ^ 2) = (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) := pow_two q11EdgeS004G020082P02LogY
  have hBridge8 : (q11EdgeS004G020082P02LogY ^ 2) = N3.frac (66183875022729511413025) (3770435729108990033372449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P02LogH0 = N3.frac (48290189682702510025435298947306703544441334162453558694200263021369683441440810729596531245831016186760551481093197521924212) (48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P02LogH1 = N3.frac (4289365742478850342968291228642694307831004271810507484985933142227935004532348463670503197882300981) (12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663) := rfl
  have hInt19 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (66183875022729511413025 : Int) * (4289365742478850342968291228642694307831004271810507484985933142227935004532348463670503197882300981 : Int) * (48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687 : Int) = (283886846226997608841031997565263210769814827899603665301937835003675828035942833437506544343547499858191895158287653677525 : Int) * 3770435729108990033372449 * 12732295757185632981017911949016112752471219381613093614518132880929203588071649331928494540123337663 := rfl
  have hBridge23 : ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH1) = N3.frac (283886846226997608841031997565263210769814827899603665301937835003675828035942833437506544343547499858191895158287653677525) (48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687 + (283886846226997608841031997565263210769814827899603665301937835003675828035942833437506544343547499858191895158287653677525 : Int) * 1) * (48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687 : Int) = (48290189682702510025435298947306703544441334162453558694200263021369683441440810729596531245831016186760551481093197521924212 : Int) * 1 * 48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH1)) = N3.frac (48290189682702510025435298947306703544441334162453558694200263021369683441440810729596531245831016186760551481093197521924212) (48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48290189682702510025435298947306703544441334162453558694200263021369683441440810729596531245831016186760551481093197521924212 : Int) * 48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687 = (48290189682702510025435298947306703544441334162453558694200263021369683441440810729596531245831016186760551481093197521924212 : Int) * 48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P02LogY ^ 2) * q11EdgeS004G020082P02LogH1)) = q11EdgeS004G020082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P02LogY ^ 2) 0 5 q11EdgeS004G020082P02LogH1 q11EdgeS004G020082P02LogH0 q11EdgeS004G020082P02LogH1_exact hBridge32
theorem q11EdgeS004G020082P02LogP0_exact : (q11EdgeS004G020082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P02LogP0 := by
  have hBridge1 : q11EdgeS004G020082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G020082P02LogP1_exact : (q11EdgeS004G020082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P02LogP1 := by
  have hBridge1 : q11EdgeS004G020082P02LogP1 = N3.frac (66183875022729511413025) (3770435729108990033372449) := rfl
  have hBridge2 : q11EdgeS004G020082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P02LogY = N3.frac (-257262268945) (1941760986607) := rfl
  have hInt4 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-257262268945 : Int) * (-257262268945 : Int) * (3770435729108990033372449 : Int) = (66183875022729511413025 : Int) * 1941760986607 * 1941760986607 := rfl
  have hBridge8 : (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) = N3.frac (66183875022729511413025) (3770435729108990033372449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P02LogY ^ 2) = (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) := pow_two q11EdgeS004G020082P02LogY
  have hBridge10 : (q11EdgeS004G020082P02LogY ^ 2) = N3.frac (66183875022729511413025) (3770435729108990033372449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (66183875022729511413025 : Int) * (3770435729108990033372449 : Int) = (66183875022729511413025 : Int) * 1 * 3770435729108990033372449 := rfl
  have hBridge15 : (q11EdgeS004G020082P02LogP0 * (q11EdgeS004G020082P02LogY ^ 2)) = N3.frac (66183875022729511413025) (3770435729108990033372449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66183875022729511413025 : Int) * 3770435729108990033372449 = (66183875022729511413025 : Int) * 3770435729108990033372449 := rfl
  have hBridge19 : (q11EdgeS004G020082P02LogP0 * (q11EdgeS004G020082P02LogY ^ 2)) = q11EdgeS004G020082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P02LogY ^ 2) 0 q11EdgeS004G020082P02LogP0 q11EdgeS004G020082P02LogP1 q11EdgeS004G020082P02LogP0_exact hBridge19
theorem q11EdgeS004G020082P02LogP2_exact : (q11EdgeS004G020082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P02LogP2 := by
  have hBridge1 : q11EdgeS004G020082P02LogP2 = N3.frac (4380305313024279284858070632824833732139650625) (14216185587341641272876646975035169546740352257601) := rfl
  have hBridge2 : q11EdgeS004G020082P02LogP1 = N3.frac (66183875022729511413025) (3770435729108990033372449) := rfl
  have hBridge3 : q11EdgeS004G020082P02LogY = N3.frac (-257262268945) (1941760986607) := rfl
  have hInt4 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-257262268945 : Int) * (-257262268945 : Int) * (3770435729108990033372449 : Int) = (66183875022729511413025 : Int) * 1941760986607 * 1941760986607 := rfl
  have hBridge8 : (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) = N3.frac (66183875022729511413025) (3770435729108990033372449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P02LogY ^ 2) = (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) := pow_two q11EdgeS004G020082P02LogY
  have hBridge10 : (q11EdgeS004G020082P02LogY ^ 2) = N3.frac (66183875022729511413025) (3770435729108990033372449) := hBridge9.trans hBridge8
  have hInt11 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14216185587341641272876646975035169546740352257601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66183875022729511413025 : Int) * (66183875022729511413025 : Int) * (14216185587341641272876646975035169546740352257601 : Int) = (4380305313024279284858070632824833732139650625 : Int) * 3770435729108990033372449 * 3770435729108990033372449 := rfl
  have hBridge15 : (q11EdgeS004G020082P02LogP1 * (q11EdgeS004G020082P02LogY ^ 2)) = N3.frac (4380305313024279284858070632824833732139650625) (14216185587341641272876646975035169546740352257601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14216185587341641272876646975035169546740352257601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14216185587341641272876646975035169546740352257601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4380305313024279284858070632824833732139650625 : Int) * 14216185587341641272876646975035169546740352257601 = (4380305313024279284858070632824833732139650625 : Int) * 14216185587341641272876646975035169546740352257601 := rfl
  have hBridge19 : (q11EdgeS004G020082P02LogP1 * (q11EdgeS004G020082P02LogY ^ 2)) = q11EdgeS004G020082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P02LogY ^ 2) 1 q11EdgeS004G020082P02LogP1 q11EdgeS004G020082P02LogP2 q11EdgeS004G020082P02LogP1_exact hBridge19
theorem q11EdgeS004G020082P02LogP3_exact : (q11EdgeS004G020082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P02LogP3 := by
  have hBridge1 : q11EdgeS004G020082P02LogP3 = N3.frac (289905579398596971759055340688156294139787762018988069634073574390625) (53601214070157196926348442334817168999782627232369322123630454948824234849) := rfl
  have hBridge2 : q11EdgeS004G020082P02LogP2 = N3.frac (4380305313024279284858070632824833732139650625) (14216185587341641272876646975035169546740352257601) := rfl
  have hBridge3 : q11EdgeS004G020082P02LogY = N3.frac (-257262268945) (1941760986607) := rfl
  have hInt4 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-257262268945 : Int) * (-257262268945 : Int) * (3770435729108990033372449 : Int) = (66183875022729511413025 : Int) * 1941760986607 * 1941760986607 := rfl
  have hBridge8 : (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) = N3.frac (66183875022729511413025) (3770435729108990033372449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P02LogY ^ 2) = (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) := pow_two q11EdgeS004G020082P02LogY
  have hBridge10 : (q11EdgeS004G020082P02LogY ^ 2) = N3.frac (66183875022729511413025) (3770435729108990033372449) := hBridge9.trans hBridge8
  have hInt11 : (14216185587341641272876646975035169546740352257601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53601214070157196926348442334817168999782627232369322123630454948824234849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4380305313024279284858070632824833732139650625 : Int) * (66183875022729511413025 : Int) * (53601214070157196926348442334817168999782627232369322123630454948824234849 : Int) = (289905579398596971759055340688156294139787762018988069634073574390625 : Int) * 14216185587341641272876646975035169546740352257601 * 3770435729108990033372449 := rfl
  have hBridge15 : (q11EdgeS004G020082P02LogP2 * (q11EdgeS004G020082P02LogY ^ 2)) = N3.frac (289905579398596971759055340688156294139787762018988069634073574390625) (53601214070157196926348442334817168999782627232369322123630454948824234849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53601214070157196926348442334817168999782627232369322123630454948824234849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53601214070157196926348442334817168999782627232369322123630454948824234849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (289905579398596971759055340688156294139787762018988069634073574390625 : Int) * 53601214070157196926348442334817168999782627232369322123630454948824234849 = (289905579398596971759055340688156294139787762018988069634073574390625 : Int) * 53601214070157196926348442334817168999782627232369322123630454948824234849 := rfl
  have hBridge19 : (q11EdgeS004G020082P02LogP2 * (q11EdgeS004G020082P02LogY ^ 2)) = q11EdgeS004G020082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P02LogY ^ 2) 2 q11EdgeS004G020082P02LogP2 q11EdgeS004G020082P02LogP3 q11EdgeS004G020082P02LogP2_exact hBridge19
theorem q11EdgeS004G020082P02LogP4_exact : (q11EdgeS004G020082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P02LogP4 := by
  have hBridge1 : q11EdgeS004G020082P02LogP4 = N3.frac (19187074635308729329919883971457002128374973913089748888714633133781314916409267297062890625) (202099932653740206047903364270097027817003482247826882770129093348082596636057925903626897462275201) := rfl
  have hBridge2 : q11EdgeS004G020082P02LogP3 = N3.frac (289905579398596971759055340688156294139787762018988069634073574390625) (53601214070157196926348442334817168999782627232369322123630454948824234849) := rfl
  have hBridge3 : q11EdgeS004G020082P02LogY = N3.frac (-257262268945) (1941760986607) := rfl
  have hInt4 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-257262268945 : Int) * (-257262268945 : Int) * (3770435729108990033372449 : Int) = (66183875022729511413025 : Int) * 1941760986607 * 1941760986607 := rfl
  have hBridge8 : (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) = N3.frac (66183875022729511413025) (3770435729108990033372449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P02LogY ^ 2) = (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) := pow_two q11EdgeS004G020082P02LogY
  have hBridge10 : (q11EdgeS004G020082P02LogY ^ 2) = N3.frac (66183875022729511413025) (3770435729108990033372449) := hBridge9.trans hBridge8
  have hInt11 : (53601214070157196926348442334817168999782627232369322123630454948824234849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (202099932653740206047903364270097027817003482247826882770129093348082596636057925903626897462275201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (289905579398596971759055340688156294139787762018988069634073574390625 : Int) * (66183875022729511413025 : Int) * (202099932653740206047903364270097027817003482247826882770129093348082596636057925903626897462275201 : Int) = (19187074635308729329919883971457002128374973913089748888714633133781314916409267297062890625 : Int) * 53601214070157196926348442334817168999782627232369322123630454948824234849 * 3770435729108990033372449 := rfl
  have hBridge15 : (q11EdgeS004G020082P02LogP3 * (q11EdgeS004G020082P02LogY ^ 2)) = N3.frac (19187074635308729329919883971457002128374973913089748888714633133781314916409267297062890625) (202099932653740206047903364270097027817003482247826882770129093348082596636057925903626897462275201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (202099932653740206047903364270097027817003482247826882770129093348082596636057925903626897462275201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (202099932653740206047903364270097027817003482247826882770129093348082596636057925903626897462275201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19187074635308729329919883971457002128374973913089748888714633133781314916409267297062890625 : Int) * 202099932653740206047903364270097027817003482247826882770129093348082596636057925903626897462275201 = (19187074635308729329919883971457002128374973913089748888714633133781314916409267297062890625 : Int) * 202099932653740206047903364270097027817003482247826882770129093348082596636057925903626897462275201 := rfl
  have hBridge19 : (q11EdgeS004G020082P02LogP3 * (q11EdgeS004G020082P02LogY ^ 2)) = q11EdgeS004G020082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P02LogY ^ 2) 3 q11EdgeS004G020082P02LogP3 q11EdgeS004G020082P02LogP4 q11EdgeS004G020082P02LogP3_exact hBridge19
theorem q11EdgeS004G020082P02LogP5_exact : (q11EdgeS004G020082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P02LogP5 := by
  have hBridge1 : q11EdgeS004G020082P02LogP5 = N3.frac (1269874949715056360286063613730238360077218919807143489986438281804211388199874614697414335144140740522134775390625) (762004806928182736771337570630816513232881259278634206807909923593111231958807426923159122245832836300037453744998569337249) := rfl
  have hBridge2 : q11EdgeS004G020082P02LogP4 = N3.frac (19187074635308729329919883971457002128374973913089748888714633133781314916409267297062890625) (202099932653740206047903364270097027817003482247826882770129093348082596636057925903626897462275201) := rfl
  have hBridge3 : q11EdgeS004G020082P02LogY = N3.frac (-257262268945) (1941760986607) := rfl
  have hInt4 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-257262268945 : Int) * (-257262268945 : Int) * (3770435729108990033372449 : Int) = (66183875022729511413025 : Int) * 1941760986607 * 1941760986607 := rfl
  have hBridge8 : (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) = N3.frac (66183875022729511413025) (3770435729108990033372449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P02LogY ^ 2) = (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) := pow_two q11EdgeS004G020082P02LogY
  have hBridge10 : (q11EdgeS004G020082P02LogY ^ 2) = N3.frac (66183875022729511413025) (3770435729108990033372449) := hBridge9.trans hBridge8
  have hInt11 : (202099932653740206047903364270097027817003482247826882770129093348082596636057925903626897462275201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (762004806928182736771337570630816513232881259278634206807909923593111231958807426923159122245832836300037453744998569337249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19187074635308729329919883971457002128374973913089748888714633133781314916409267297062890625 : Int) * (66183875022729511413025 : Int) * (762004806928182736771337570630816513232881259278634206807909923593111231958807426923159122245832836300037453744998569337249 : Int) = (1269874949715056360286063613730238360077218919807143489986438281804211388199874614697414335144140740522134775390625 : Int) * 202099932653740206047903364270097027817003482247826882770129093348082596636057925903626897462275201 * 3770435729108990033372449 := rfl
  have hBridge15 : (q11EdgeS004G020082P02LogP4 * (q11EdgeS004G020082P02LogY ^ 2)) = N3.frac (1269874949715056360286063613730238360077218919807143489986438281804211388199874614697414335144140740522134775390625) (762004806928182736771337570630816513232881259278634206807909923593111231958807426923159122245832836300037453744998569337249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (762004806928182736771337570630816513232881259278634206807909923593111231958807426923159122245832836300037453744998569337249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (762004806928182736771337570630816513232881259278634206807909923593111231958807426923159122245832836300037453744998569337249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1269874949715056360286063613730238360077218919807143489986438281804211388199874614697414335144140740522134775390625 : Int) * 762004806928182736771337570630816513232881259278634206807909923593111231958807426923159122245832836300037453744998569337249 = (1269874949715056360286063613730238360077218919807143489986438281804211388199874614697414335144140740522134775390625 : Int) * 762004806928182736771337570630816513232881259278634206807909923593111231958807426923159122245832836300037453744998569337249 := rfl
  have hBridge19 : (q11EdgeS004G020082P02LogP4 * (q11EdgeS004G020082P02LogY ^ 2)) = q11EdgeS004G020082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P02LogY ^ 2) 4 q11EdgeS004G020082P02LogP4 q11EdgeS004G020082P02LogP5 q11EdgeS004G020082P02LogP4_exact hBridge19
theorem q11EdgeS004G020082P02LogP6_exact : (q11EdgeS004G020082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P02LogP6 := by
  have hBridge1 : q11EdgeS004G020082P02LogP6 = N3.frac (84045244966436212929790719965973578605688275235079815806384113125715279718935570451405562045026771290740392027760938646753455840087890625) (2873090149794817857100722472872824777341397227036748824341051906261117606173534093577827453400792915894997426500490334915063497436411528790306052801) := rfl
  have hBridge2 : q11EdgeS004G020082P02LogP5 = N3.frac (1269874949715056360286063613730238360077218919807143489986438281804211388199874614697414335144140740522134775390625) (762004806928182736771337570630816513232881259278634206807909923593111231958807426923159122245832836300037453744998569337249) := rfl
  have hBridge3 : q11EdgeS004G020082P02LogY = N3.frac (-257262268945) (1941760986607) := rfl
  have hInt4 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-257262268945 : Int) * (-257262268945 : Int) * (3770435729108990033372449 : Int) = (66183875022729511413025 : Int) * 1941760986607 * 1941760986607 := rfl
  have hBridge8 : (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) = N3.frac (66183875022729511413025) (3770435729108990033372449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P02LogY ^ 2) = (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) := pow_two q11EdgeS004G020082P02LogY
  have hBridge10 : (q11EdgeS004G020082P02LogY ^ 2) = N3.frac (66183875022729511413025) (3770435729108990033372449) := hBridge9.trans hBridge8
  have hInt11 : (762004806928182736771337570630816513232881259278634206807909923593111231958807426923159122245832836300037453744998569337249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2873090149794817857100722472872824777341397227036748824341051906261117606173534093577827453400792915894997426500490334915063497436411528790306052801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1269874949715056360286063613730238360077218919807143489986438281804211388199874614697414335144140740522134775390625 : Int) * (66183875022729511413025 : Int) * (2873090149794817857100722472872824777341397227036748824341051906261117606173534093577827453400792915894997426500490334915063497436411528790306052801 : Int) = (84045244966436212929790719965973578605688275235079815806384113125715279718935570451405562045026771290740392027760938646753455840087890625 : Int) * 762004806928182736771337570630816513232881259278634206807909923593111231958807426923159122245832836300037453744998569337249 * 3770435729108990033372449 := rfl
  have hBridge15 : (q11EdgeS004G020082P02LogP5 * (q11EdgeS004G020082P02LogY ^ 2)) = N3.frac (84045244966436212929790719965973578605688275235079815806384113125715279718935570451405562045026771290740392027760938646753455840087890625) (2873090149794817857100722472872824777341397227036748824341051906261117606173534093577827453400792915894997426500490334915063497436411528790306052801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2873090149794817857100722472872824777341397227036748824341051906261117606173534093577827453400792915894997426500490334915063497436411528790306052801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2873090149794817857100722472872824777341397227036748824341051906261117606173534093577827453400792915894997426500490334915063497436411528790306052801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84045244966436212929790719965973578605688275235079815806384113125715279718935570451405562045026771290740392027760938646753455840087890625 : Int) * 2873090149794817857100722472872824777341397227036748824341051906261117606173534093577827453400792915894997426500490334915063497436411528790306052801 = (84045244966436212929790719965973578605688275235079815806384113125715279718935570451405562045026771290740392027760938646753455840087890625 : Int) * 2873090149794817857100722472872824777341397227036748824341051906261117606173534093577827453400792915894997426500490334915063497436411528790306052801 := rfl
  have hBridge19 : (q11EdgeS004G020082P02LogP5 * (q11EdgeS004G020082P02LogY ^ 2)) = q11EdgeS004G020082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P02LogY ^ 2) 5 q11EdgeS004G020082P02LogP5 q11EdgeS004G020082P02LogP6 q11EdgeS004G020082P02LogP5_exact hBridge19
def q11EdgeS004G020082P02LogPositive : QI := ⟨((615588576001 : Rat) / 549755813888), ((615588576011 : Rat) / 549755813888)⟩
theorem q11EdgeS004G020082P02LogPositive_exact : logPos q11EdgeS004G020082P02LogArgument q11EdgeS004G020082P02LogK = q11EdgeS004G020082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G020082P02LogArgument q11EdgeS004G020082P02LogK q11EdgeS004G020082P02LogDown q11EdgeS004G020082P02LogUp q11EdgeS004G020082P02LogY q11EdgeS004G020082P02LogH0 q11EdgeS004G020082P02LogP6 q11EdgeS004G020082P02LogPositive
    q11EdgeS004G020082P02LogDown_exact q11EdgeS004G020082P02LogUp_exact q11EdgeS004G020082P02LogY_exact q11EdgeS004G020082P02LogH0_exact q11EdgeS004G020082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P02LogDown = N3.frac (842249358831) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G020082P02LogUp = N3.frac (52640584927) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G020082P02LogY = N3.frac (-257262268945) (1941760986607) := rfl
  have hBridge7 : q11EdgeS004G020082P02LogH0 = N3.frac (48290189682702510025435298947306703544441334162453558694200263021369683441440810729596531245831016186760551481093197521924212) (48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687) := rfl
  have hBridge8 : q11EdgeS004G020082P02LogP6 = N3.frac (84045244966436212929790719965973578605688275235079815806384113125715279718935570451405562045026771290740392027760938646753455840087890625) (2873090149794817857100722472872824777341397227036748824341051906261117606173534093577827453400792915894997426500490334915063497436411528790306052801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (842249358831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 842249358830 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G020082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1941760986607 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1941760986606 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-257262268945 : Int) * 1 < (0 : Int) * 1941760986607 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257262268944 rfl
  have hBridge16 : q11EdgeS004G020082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G020082P02LogY) = N3.frac (257262268945) (1941760986607) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-257262268945) (1941760986607))
  have hInt18 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93216765959109113576641962591149871665863232665720163823187521110167976088412709724582248230127190857926544528261254586250307330379121009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-257262268945 : Int) * (48290189682702510025435298947306703544441334162453558694200263021369683441440810729596531245831016186760551481093197521924212 : Int) * (93216765959109113576641962591149871665863232665720163823187521110167976088412709724582248230127190857926544528261254586250307330379121009 : Int) = (-12423243765556477348590094668478492550651451269075743737859691077093345783781459008216304492704074796261041343445516263495274161451196340 : Int) * 1941760986607 * 48006302836475512416594266949741440333671519334553955028898325186366007613404867896159024701487468686902359585934909868246687 := rfl
  have hBridge22 : (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogH0) = N3.frac (-12423243765556477348590094668478492550651451269075743737859691077093345783781459008216304492704074796261041343445516263495274161451196340) (93216765959109113576641962591149871665863232665720163823187521110167976088412709724582248230127190857926544528261254586250307330379121009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (93216765959109113576641962591149871665863232665720163823187521110167976088412709724582248230127190857926544528261254586250307330379121009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93216765959109113576641962591149871665863232665720163823187521110167976088412709724582248230127190857926544528261254586250307330379121009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12423243765556477348590094668478492550651451269075743737859691077093345783781459008216304492704074796261041343445516263495274161451196340 : Int) * (93216765959109113576641962591149871665863232665720163823187521110167976088412709724582248230127190857926544528261254586250307330379121009 : Int) = (-24846487531112954697180189336956985101302902538151487475719382154186691567562918016432608985408149592522082686891032526990548322902392680 : Int) * 1 * 93216765959109113576641962591149871665863232665720163823187521110167976088412709724582248230127190857926544528261254586250307330379121009 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogH0)) = N3.frac (-24846487531112954697180189336956985101302902538151487475719382154186691567562918016432608985408149592522082686891032526990548322902392680) (93216765959109113576641962591149871665863232665720163823187521110167976088412709724582248230127190857926544528261254586250307330379121009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2873090149794817857100722472872824777341397227036748824341051906261117606173534093577827453400792915894997426500490334915063497436411528790306052801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5578854363876438940819760409498033033289466578034771372198128286153785803525979635597633698455133969764366575297318080093941556328178465389533866304353595836207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (257262268945 : Int) * (84045244966436212929790719965973578605688275235079815806384113125715279718935570451405562045026771290740392027760938646753455840087890625 : Int) * (5578854363876438940819760409498033033289466578034771372198128286153785803525979635597633698455133969764366575297318080093941556328178465389533866304353595836207 : Int) = (21621670414103720508931106602451476028020675170360286672523051758923068886548706734596492756096561435523459522020568504306731907440871830406494140625 : Int) * 1941760986607 * 2873090149794817857100722472872824777341397227036748824341051906261117606173534093577827453400792915894997426500490334915063497436411528790306052801 := rfl
  have hBridge32 : ((-q11EdgeS004G020082P02LogY) * q11EdgeS004G020082P02LogP6) = N3.frac (21621670414103720508931106602451476028020675170360286672523051758923068886548706734596492756096561435523459522020568504306731907440871830406494140625) (5578854363876438940819760409498033033289466578034771372198128286153785803525979635597633698455133969764366575297318080093941556328178465389533866304353595836207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1941760986607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-257262268945 : Int) * (-257262268945 : Int) * (3770435729108990033372449 : Int) = (66183875022729511413025 : Int) * 1941760986607 * 1941760986607 := rfl
  have hBridge37 : (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) = N3.frac (66183875022729511413025) (3770435729108990033372449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G020082P02LogY ^ 2) = (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogY) := pow_two q11EdgeS004G020082P02LogY
  have hBridge39 : (q11EdgeS004G020082P02LogY ^ 2) = N3.frac (66183875022729511413025) (3770435729108990033372449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3770435729108990033372449 - (66183875022729511413025 : Int) * 1) * (3770435729108990033372449 : Int) = (3704251854086260521959424 : Int) * 1 * 3770435729108990033372449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G020082P02LogY ^ 2)) = N3.frac (3704251854086260521959424) (3770435729108990033372449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5578854363876438940819760409498033033289466578034771372198128286153785803525979635597633698455133969764366575297318080093941556328178465389533866304353595836207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3770435729108990033372449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5480926637078649984786901274904558212982018799181891332140706501121797993404601590205578493276990035647078594765683148728516443473535974402632343680953071173632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3704251854086260521959424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (21621670414103720508931106602451476028020675170360286672523051758923068886548706734596492756096561435523459522020568504306731907440871830406494140625 : Int) * 3770435729108990033372449 * (5480926637078649984786901274904558212982018799181891332140706501121797993404601590205578493276990035647078594765683148728516443473535974402632343680953071173632 : Int) = (21621670414103720508931106602451476028020675170360286672523051758923068886548706734596492756096561435523459522020568504306731907440871830406494140625 : Int) * 5578854363876438940819760409498033033289466578034771372198128286153785803525979635597633698455133969764366575297318080093941556328178465389533866304353595836207 * (3704251854086260521959424 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G020082P02LogY) * q11EdgeS004G020082P02LogP6) / ((1 : Rat) - (q11EdgeS004G020082P02LogY ^ 2))) = N3.frac (21621670414103720508931106602451476028020675170360286672523051758923068886548706734596492756096561435523459522020568504306731907440871830406494140625) (5480926637078649984786901274904558212982018799181891332140706501121797993404601590205578493276990035647078594765683148728516443473535974402632343680953071173632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5480926637078649984786901274904558212982018799181891332140706501121797993404601590205578493276990035647078594765683148728516443473535974402632343680953071173632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2740463318539324992393450637452279106491009399590945666070353250560898996702300795102789246638495017823539297382841574364258221736767987201316171840476535586816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (21621670414103720508931106602451476028020675170360286672523051758923068886548706734596492756096561435523459522020568504306731907440871830406494140625 : Int) * (2740463318539324992393450637452279106491009399590945666070353250560898996702300795102789246638495017823539297382841574364258221736767987201316171840476535586816 : Int) = (21621670414103720508931106602451476028020675170360286672523051758923068886548706734596492756096561435523459522020568504306731907440871830406494140625 : Int) * 1 * 5480926637078649984786901274904558212982018799181891332140706501121797993404601590205578493276990035647078594765683148728516443473535974402632343680953071173632 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G020082P02LogY) * q11EdgeS004G020082P02LogP6) / ((1 : Rat) - (q11EdgeS004G020082P02LogY ^ 2)))) = N3.frac (21621670414103720508931106602451476028020675170360286672523051758923068886548706734596492756096561435523459522020568504306731907440871830406494140625) (2740463318539324992393450637452279106491009399590945666070353250560898996702300795102789246638495017823539297382841574364258221736767987201316171840476535586816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G020082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G020082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G020082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G020082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((52640584927 : Int) * 1099511627776 - (842249358831 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G020082P02LogUp - q11EdgeS004G020082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (842249358831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (842249358831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (842249358831 : Int) = (1 : Int) * 1099511627776 * (842249358831 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G020082P02LogUp - q11EdgeS004G020082P02LogDown) / q11EdgeS004G020082P02LogDown) = N3.frac (1) (842249358831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (93216765959109113576641962591149871665863232665720163823187521110167976088412709724582248230127190857926544528261254586250307330379121009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2740463318539324992393450637452279106491009399590945666070353250560898996702300795102789246638495017823539297382841574364258221736767987201316171840476535586816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24846487531112954697180189336956985101302902538151487475719382154186691567562918016432608985408149592522082686891032526990548322902392680 : Int) * 2740463318539324992393450637452279106491009399590945666070353250560898996702300795102789246638495017823539297382841574364258221736767987201316171840476535586816 - (21621670414103720508931106602451476028020675170360286672523051758923068886548706734596492756096561435523459522020568504306731907440871830406494140625 : Int) * 93216765959109113576641962591149871665863232665720163823187521110167976088412709724582248230127190857926544528261254586250307330379121009) * (57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136 : Int) = (-15339607917896774429319486223782989670355416764317967151973717183410408682869708475584721287951600604924310649074414284180973715487386702974699171584484956055845 : Int) * 93216765959109113576641962591149871665863232665720163823187521110167976088412709724582248230127190857926544528261254586250307330379121009 * 2740463318539324992393450637452279106491009399590945666070353250560898996702300795102789246638495017823539297382841574364258221736767987201316171840476535586816 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P02LogY) * q11EdgeS004G020082P02LogP6) / ((1 : Rat) - (q11EdgeS004G020082P02LogY ^ 2))))) = N3.frac (-15339607917896774429319486223782989670355416764317967151973717183410408682869708475584721287951600604924310649074414284180973715487386702974699171584484956055845) (57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G020082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (27441849560416138095980865185975008600383375831322602742899617319955291238187940929965293016151616751811182615775906115364753082500518670667476467442515968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-15339607917896774429319486223782989670355416764317967151973717183410408682869708475584721287951600604924310649074414284180973715487386702974699171584484956055845 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136) * (27441849560416138095980865185975008600383375831322602742899617319955291238187940929965293016151616751811182615775906115364753082500518670667476467442515968000000000000000000000 : Int) = (30727986256785188267036813847181565682645693075270767197051549853071888608805520475676791543621357272299176718646582323145628626026035709162313849543018843042149414938093025687 : Int) * 57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P02LogY) * q11EdgeS004G020082P02LogP6) / ((1 : Rat) - (q11EdgeS004G020082P02LogY ^ 2))))) + ((q11EdgeS004G020082P02LogK : Rat) * L2.lo)) = N3.frac (30727986256785188267036813847181565682645693075270767197051549853071888608805520475676791543621357272299176718646582323145628626026035709162313849543018843042149414938093025687) (27441849560416138095980865185975008600383375831322602742899617319955291238187940929965293016151616751811182615775906115364753082500518670667476467442515968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (93216765959109113576641962591149871665863232665720163823187521110167976088412709724582248230127190857926544528261254586250307330379121009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2740463318539324992393450637452279106491009399590945666070353250560898996702300795102789246638495017823539297382841574364258221736767987201316171840476535586816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24846487531112954697180189336956985101302902538151487475719382154186691567562918016432608985408149592522082686891032526990548322902392680 : Int) * 2740463318539324992393450637452279106491009399590945666070353250560898996702300795102789246638495017823539297382841574364258221736767987201316171840476535586816 + (21621670414103720508931106602451476028020675170360286672523051758923068886548706734596492756096561435523459522020568504306731907440871830406494140625 : Int) * 93216765959109113576641962591149871665863232665720163823187521110167976088412709724582248230127190857926544528261254586250307330379121009) * (57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136 : Int) = (-15339607916988664271927129962407883193052454771141098794818585143164440508994939582349675605098547909168255068782428984256109838306503962862182554707412202149595 : Int) * 93216765959109113576641962591149871665863232665720163823187521110167976088412709724582248230127190857926544528261254586250307330379121009 * 2740463318539324992393450637452279106491009399590945666070353250560898996702300795102789246638495017823539297382841574364258221736767987201316171840476535586816 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P02LogY) * q11EdgeS004G020082P02LogP6) / ((1 : Rat) - (q11EdgeS004G020082P02LogY ^ 2))))) = N3.frac (-15339607916988664271927129962407883193052454771141098794818585143164440508994939582349675605098547909168255068782428984256109838306503962862182554707412202149595) (57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (842249358831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15339607916988664271927129962407883193052454771141098794818585143164440508994939582349675605098547909168255068782428984256109838306503962862182554707412202149595 : Int) * 842249358831 + (1 : Int) * 57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136) * (57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136 : Int) = (-15339607916920335659876653637525583149305426441696494272338268214497414976469118813007170202590972967572854507006617623638438186263090615661512279803539089118939 : Int) * 57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136 * 842249358831 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P02LogY) * q11EdgeS004G020082P02LogP6) / ((1 : Rat) - (q11EdgeS004G020082P02LogY ^ 2))))) + ((q11EdgeS004G020082P02LogUp - q11EdgeS004G020082P02LogDown) / q11EdgeS004G020082P02LogDown)) = N3.frac (-15339607916920335659876653637525583149305426441696494272338268214497414976469118813007170202590972967572854507006617623638438186263090615661512279803539089118939) (57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G020082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (27441849560416138095980865185975008600383375831322602742899617319955291238187940929965293016151616751811182615775906115364753082500518670667476467442515968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15339607916920335659876653637525583149305426441696494272338268214497414976469118813007170202590972967572854507006617623638438186263090615661512279803539089118939 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136) * (27441849560416138095980865185975008600383375831322602742899617319955291238187940929965293016151616751811182615775906115364753082500518670667476467442515968000000000000000000000 : Int) = (30727986257250790555072174205246244909869335066597322736234246845800986654333715141156980315451975306063907787461152488441765567799629341591668391843190753518529419447685088873 : Int) * 57549729689325824840262463386497861236311197391409858987477418261778878930748316697158574179408395374294325245039673061649422656472127731227639608650007247323136 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P02LogY) * q11EdgeS004G020082P02LogP6) / ((1 : Rat) - (q11EdgeS004G020082P02LogY ^ 2))))) + ((q11EdgeS004G020082P02LogUp - q11EdgeS004G020082P02LogDown) / q11EdgeS004G020082P02LogDown)) + ((q11EdgeS004G020082P02LogK : Rat) * L2.hi)) = N3.frac (30727986257250790555072174205246244909869335066597322736234246845800986654333715141156980315451975306063907787461152488441765567799629341591668391843190753518529419447685088873) (27441849560416138095980865185975008600383375831322602742899617319955291238187940929965293016151616751811182615775906115364753082500518670667476467442515968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (27441849560416138095980865185975008600383375831322602742899617319955291238187940929965293016151616751811182615775906115364753082500518670667476467442515968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1231177152002 : Int) * 27441849560416138095980865185975008600383375831322602742899617319955291238187940929965293016151616751811182615775906115364753082500518670667476467442515968000000000000000000000 ≤ (30727986256785188267036813847181565682645693075270767197051549853071888608805520475676791543621357272299176718646582323145628626026035709162313849543018843042149414938093025687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15962941287007234874677031378565846112491342885310247376458409611616567851010089061182145541437179837273375215325817773729759097147564551400915718665787060388712942426350682112 rfl
  have hInt115 : (30727986256785188267036813847181565682645693075270767197051549853071888608805520475676791543621357272299176718646582323145628626026035709162313849543018843042149414938093025687 : Int) * 1099511627776 < ((1231177152002 : Int)+1) * 27441849560416138095980865185975008600383375831322602742899617319955291238187940929965293016151616751811182615775906115364753082500518670667476467442515968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11478908273408903221303833807409162487892032946012355366441207708338723387177851868783147474714436914537807400450088341634993985352954119266560748776728907611287057573649317887 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P02LogY) * q11EdgeS004G020082P02LogP6) / ((1 : Rat) - (q11EdgeS004G020082P02LogY ^ 2))))) + ((q11EdgeS004G020082P02LogK : Rat) * L2.lo))) = N3.frac (1231177152002) 1099511627776 := root129_rdn_cert (1231177152002 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (27441849560416138095980865185975008600383375831322602742899617319955291238187940929965293016151616751811182615775906115364753082500518670667476467442515968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1231177152022 : Int)-1) * 27441849560416138095980865185975008600383375831322602742899617319955291238187940929965293016151616751811182615775906115364753082500518670667476467442515968000000000000000000000 < (30727986257250790555072174205246244909869335066597322736234246845800986654333715141156980315451975306063907787461152488441765567799629341591668391843190753518529419447685088873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6502929253089687393478259061001061779734356552217314390716309171471508670161364587082667895316448444049218666104515515889917775185943938200327329774310026668502941795455336447 rfl
  have hInt119 : (30727986257250790555072174205246244909869335066597322736234246845800986654333715141156980315451975306063907787461152488441765567799629341591668391843190753518529419447685088873 : Int) * 1099511627776 ≤ (1231177152022 : Int) * 27441849560416138095980865185975008600383375831322602742899617319955291238187940929965293016151616751811182615775906115364753082500518670667476467442515968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20938920307326450702502606124973946820649019279105288352183308148483782568026576342882625120835168307761963949671390599474835307314574732467149137668205941331497058204544663552 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P02LogY) * q11EdgeS004G020082P02LogP6) / ((1 : Rat) - (q11EdgeS004G020082P02LogY ^ 2))))) + ((q11EdgeS004G020082P02LogUp - q11EdgeS004G020082P02LogDown) / q11EdgeS004G020082P02LogDown)) + ((q11EdgeS004G020082P02LogK : Rat) * L2.hi))) = N3.frac (1231177152022) 1099511627776 := root129_rup_cert (1231177152022 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G020082P02LogPositive.lo = N3.frac (615588576001) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G020082P02LogPositive.hi = N3.frac (615588576011) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1231177152002 : Int) * 549755813888 = (615588576001 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P02LogY) * q11EdgeS004G020082P02LogP6) / ((1 : Rat) - (q11EdgeS004G020082P02LogY ^ 2))))) + ((q11EdgeS004G020082P02LogK : Rat) * L2.lo))) = q11EdgeS004G020082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1231177152022 : Int) * 549755813888 = (615588576011 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G020082P02LogY * q11EdgeS004G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P02LogY) * q11EdgeS004G020082P02LogP6) / ((1 : Rat) - (q11EdgeS004G020082P02LogY ^ 2))))) + ((q11EdgeS004G020082P02LogUp - q11EdgeS004G020082P02LogDown) / q11EdgeS004G020082P02LogDown)) + ((q11EdgeS004G020082P02LogK : Rat) * L2.hi))) = q11EdgeS004G020082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G020082P02LogValue : QI := ⟨((615588576001 : Rat) / 549755813888), ((615588576011 : Rat) / 549755813888)⟩
theorem q11EdgeS004G020082P02LogValue_exact : logI q11EdgeS004G020082P02LogArgument = q11EdgeS004G020082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G020082P02LogArgument q11EdgeS004G020082P02LogK q11EdgeS004G020082P02LogPositive q11EdgeS004G020082P02LogValue q11EdgeS004G020082P02LogK_exact q11EdgeS004G020082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P02LogArgument = N3.frac (101576430335735862543747299537820306163262521) (33150653393527298359355878426495338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33150653393527298359355878426495338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33150653393527298359355878426495338024999999 rfl
  have hInt7 : (0 : Int) * 33150653393527298359355878426495338025000000 < (101576430335735862543747299537820306163262521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101576430335735862543747299537820306163262520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G020082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P02LogPositive.lo = N3.frac (615588576001) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G020082P02LogPositive.hi = N3.frac (615588576011) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G020082P02LogValue.lo = N3.frac (615588576001) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G020082P02LogValue.hi = N3.frac (615588576011) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (615588576001 : Int) * 549755813888 = (615588576001 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G020082P02LogPositive.lo = q11EdgeS004G020082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (615588576011 : Int) * 549755813888 = (615588576011 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G020082P02LogPositive.hi = q11EdgeS004G020082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G020082P02AtanMagnitude : Rat := ((9039369201607383880789 : Rat) / 4457155457550000000000)
def q11EdgeS004G020082P02AtanReduced : Rat := ((4457155457550000000000 : Rat) / 9039369201607383880789)
def q11EdgeS004G020082P02AtanRatio : Rat := ((-125058286507383880789 : Rat) / 22535893860764767761578)
def q11EdgeS004G020082P02AtanDown : Rat := ((-6101512593 : Rat) / 1099511627776)
def q11EdgeS004G020082P02AtanUp : Rat := ((-381344537 : Rat) / 68719476736)
def q11EdgeS004G020082P02AtanIndex : Nat := 2
theorem q11EdgeS004G020082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G020082P02AtanArgument = q11EdgeS004G020082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G020082P02AtanArgument = N3.frac (9039369201607383880789) (4457155457550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt5 : (0 : Int) * 4457155457550000000000 ≤ (9039369201607383880789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9039369201607383880789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G020082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G020082P02AtanMagnitude = N3.frac (9039369201607383880789) (4457155457550000000000) := rfl
  have hInt8 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9039369201607383880789 : Int) * 4457155457550000000000 = (9039369201607383880789 : Int) * 4457155457550000000000 := rfl
  have hBridge11 : q11EdgeS004G020082P02AtanArgument = q11EdgeS004G020082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G020082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G020082P02AtanMagnitude = q11EdgeS004G020082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G020082P02AtanMagnitude = N3.frac (9039369201607383880789) (4457155457550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt5 : (1 : Int) * 4457155457550000000000 < (9039369201607383880789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4582213744057383880788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G020082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9039369201607383880789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9039369201607383880789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4457155457550000000000 * (9039369201607383880789 : Int) = (4457155457550000000000 : Int) * 1 * (9039369201607383880789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G020082P02AtanMagnitude) = N3.frac (4457155457550000000000) (9039369201607383880789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G020082P02AtanReduced = N3.frac (4457155457550000000000) (9039369201607383880789) := rfl
  have hInt14 : (9039369201607383880789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9039369201607383880789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4457155457550000000000 : Int) * 9039369201607383880789 = (4457155457550000000000 : Int) * 9039369201607383880789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G020082P02AtanMagnitude) = q11EdgeS004G020082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G020082P02AtanIndex_exact : atIdx q11EdgeS004G020082P02AtanReduced = q11EdgeS004G020082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G020082P02AtanReduced = N3.frac (4457155457550000000000) (9039369201607383880789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9039369201607383880789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9039369201607383880788 rfl
  have hInt12 : (1 : Int) * 9039369201607383880789 ≤ (4457155457550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26617874458792616119211 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (9039369201607383880789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9039369201607383880788 rfl
  have hInt24 : (3 : Int) * 9039369201607383880789 ≤ (4457155457550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8539136055577848357633 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (9039369201607383880789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9039369201607383880788 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (4457155457550000000000 : Int) * 8 < (5 : Int) * 9039369201607383880789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9539602347636919403944 rfl
  have hBridge37 : q11EdgeS004G020082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G020082P02AtanIndex]
theorem q11EdgeS004G020082P02AtanRatio_exact : (q11EdgeS004G020082P02AtanReduced - (q11EdgeS004G020082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G020082P02AtanReduced * ((q11EdgeS004G020082P02AtanIndex : Rat) / 4)) = q11EdgeS004G020082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G020082P02AtanReduced = N3.frac (4457155457550000000000) (9039369201607383880789) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G020082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G020082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G020082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G020082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9039369201607383880789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18078738403214767761578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4457155457550000000000 : Int) * 2 - (1 : Int) * 9039369201607383880789) * (18078738403214767761578 : Int) = (-125058286507383880789 : Int) * 9039369201607383880789 * 2 := rfl
  have hBridge16 : (q11EdgeS004G020082P02AtanReduced - ((q11EdgeS004G020082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-125058286507383880789) (18078738403214767761578) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9039369201607383880789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9039369201607383880789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4457155457550000000000 : Int) * (1 : Int) * (9039369201607383880789 : Int) = (2228577728775000000000 : Int) * 9039369201607383880789 * 2 := rfl
  have hBridge22 : (q11EdgeS004G020082P02AtanReduced * ((q11EdgeS004G020082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2228577728775000000000) (9039369201607383880789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9039369201607383880789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9039369201607383880789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9039369201607383880789 + (2228577728775000000000 : Int) * 1) * (9039369201607383880789 : Int) = (11267946930382383880789 : Int) * 1 * 9039369201607383880789 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G020082P02AtanReduced * ((q11EdgeS004G020082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11267946930382383880789) (9039369201607383880789) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (18078738403214767761578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9039369201607383880789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22535893860764767761578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11267946930382383880789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-125058286507383880789 : Int) * 9039369201607383880789 * (22535893860764767761578 : Int) = (-125058286507383880789 : Int) * 18078738403214767761578 * (11267946930382383880789 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082P02AtanReduced - ((q11EdgeS004G020082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P02AtanReduced * ((q11EdgeS004G020082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-125058286507383880789) (22535893860764767761578) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G020082P02AtanRatio = N3.frac (-125058286507383880789) (22535893860764767761578) := rfl
  have hInt35 : (22535893860764767761578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (22535893860764767761578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-125058286507383880789 : Int) * 22535893860764767761578 = (-125058286507383880789 : Int) * 22535893860764767761578 := rfl
  have hBridge38 : ((q11EdgeS004G020082P02AtanReduced - ((q11EdgeS004G020082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P02AtanReduced * ((q11EdgeS004G020082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G020082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G020082P02AtanDown_exact : rdn q11EdgeS004G020082P02AtanRatio = q11EdgeS004G020082P02AtanDown := by
  have hBridge1 : q11EdgeS004G020082P02AtanRatio = N3.frac (-125058286507383880789) (22535893860764767761578) := rfl
  have hInt2 : 0 < (22535893860764767761578 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-6101512593 : Int) * 22535893860764767761578 ≤ (-125058286507383880789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21356590498371263356490 rfl
  have hInt4 : (-125058286507383880789 : Int) * 1099511627776 < ((-6101512593 : Int)+1) * 22535893860764767761578 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1179303362393504405087 rfl
  have hBridge5 : (rdn q11EdgeS004G020082P02AtanRatio) = N3.frac (-6101512593) 1099511627776 := root129_rdn_cert (-6101512593 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P02AtanDown = N3.frac (-6101512593) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-6101512593 : Int) * 1099511627776 = (-6101512593 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G020082P02AtanRatio) = q11EdgeS004G020082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G020082P02AtanUp_exact : rup q11EdgeS004G020082P02AtanRatio = q11EdgeS004G020082P02AtanUp := by
  have hBridge1 : q11EdgeS004G020082P02AtanRatio = N3.frac (-125058286507383880789) (22535893860764767761578) := rfl
  have hInt2 : 0 < (22535893860764767761578 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-6101512592 : Int)-1) * 22535893860764767761578 < (-125058286507383880789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21356590498371263356489 rfl
  have hInt4 : (-125058286507383880789 : Int) * 1099511627776 ≤ (-6101512592 : Int) * 22535893860764767761578 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1179303362393504405088 rfl
  have hBridge5 : (rup q11EdgeS004G020082P02AtanRatio) = N3.frac (-6101512592) 1099511627776 := root129_rup_cert (-6101512592 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P02AtanUp = N3.frac (-381344537) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-6101512592 : Int) * 68719476736 = (-381344537 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G020082P02AtanRatio) = q11EdgeS004G020082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G020082P02AtanH0 : Rat := ((90377818022691978087418388128333084309794850257785198229053916114631430734170015716820766243335369004344018733059427839767 : Rat) / (35 * 2 ^ 400))
def q11EdgeS004G020082P02AtanH1 : Rat := ((74758164970865289631097947417754516456258067649098946602064808849251502604465646921345414434138971 : Rat) / (105 * 2 ^ 320))
def q11EdgeS004G020082P02AtanH2 : Rat := ((12367657412718008066945524413895359287764768761715089621722547124877190487 : Rat) / (35 * 2 ^ 240))
def q11EdgeS004G020082P02AtanH3 : Rat := ((1461466633202751259301862523140767424816027323061 : Rat) / (7 * 2 ^ 160))
def q11EdgeS004G020082P02AtanH4 : Rat := ((1208895359968874371228645 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G020082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P02AtanP1 : Rat := ((37228455922537583649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G020082P02AtanP2 : Rat := ((1385957930376323688446657834935672155201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G020082P02AtanP3 : Rat := ((51597073721506379629313053887758915996102329867782647908449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G020082P02AtanP4 : Rat := ((1920879384773022500640609135137548918395711385777719555803863371286484231350401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G020082P02AtanP5 : Rat := ((71511373508533579488768290423352264812063493943726539925638779976956898640610084182995030767193249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G020082P02AtanP6 : Rat := ((2662258016622564199970213008397668122116054863479420832337174392057365160731694863682282193502779366441165594285585601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G020082P02AtanH6_exact : hsum (-q11EdgeS004G020082P02AtanDown ^ 2) 6 0 = q11EdgeS004G020082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G020082P02AtanDown = N3.frac (-6101512593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6101512593 : Int) * (-6101512593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37228455922537583649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P02AtanDown ^ 2) = (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) := pow_two q11EdgeS004G020082P02AtanDown
  have hBridge8 : (q11EdgeS004G020082P02AtanDown ^ 2) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P02AtanDown ^ 2)) = N3.frac (-37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G020082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G020082P02AtanH5_exact : hsum (-q11EdgeS004G020082P02AtanDown ^ 2) 5 1 = q11EdgeS004G020082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G020082P02AtanDown = N3.frac (-6101512593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6101512593 : Int) * (-6101512593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37228455922537583649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P02AtanDown ^ 2) = (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) := pow_two q11EdgeS004G020082P02AtanDown
  have hBridge8 : (q11EdgeS004G020082P02AtanDown ^ 2) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P02AtanDown ^ 2)) = N3.frac (-37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-37228455922537583649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH6)) = q11EdgeS004G020082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P02AtanDown ^ 2) 5 0 q11EdgeS004G020082P02AtanH6 q11EdgeS004G020082P02AtanH5 q11EdgeS004G020082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e61707512f2f5680 : q11EdgeS004G020082P02AtanH4 = N3.frac (1208895359968874371228645) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P02AtanH4_exact : hsum (-q11EdgeS004G020082P02AtanDown ^ 2) 4 2 = q11EdgeS004G020082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G020082P02AtanDown = N3.frac (-6101512593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6101512593 : Int) * (-6101512593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37228455922537583649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P02AtanDown ^ 2) = (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) := pow_two q11EdgeS004G020082P02AtanDown
  have hBridge8 : (q11EdgeS004G020082P02AtanDown ^ 2) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P02AtanDown ^ 2)) = N3.frac (-37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P02AtanH4 = N3.frac (1208895359968874371228645) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e61707512f2f5680
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-37228455922537583649 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-3384405083867053059 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH5) = N3.frac (-3384405083867053059) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-3384405083867053059 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208895359968874371228645 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH5)) = N3.frac (1208895359968874371228645) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208895359968874371228645 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208895359968874371228645 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH5)) = q11EdgeS004G020082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P02AtanDown ^ 2) 4 1 q11EdgeS004G020082P02AtanH5 q11EdgeS004G020082P02AtanH4 q11EdgeS004G020082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aca93612688df473 : q11EdgeS004G020082P02AtanH3 = N3.frac (1461466633202751259301862523140767424816027323061) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P02AtanH3_exact : hsum (-q11EdgeS004G020082P02AtanDown ^ 2) 3 3 = q11EdgeS004G020082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G020082P02AtanDown = N3.frac (-6101512593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6101512593 : Int) * (-6101512593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37228455922537583649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P02AtanDown ^ 2) = (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) := pow_two q11EdgeS004G020082P02AtanDown
  have hBridge8 : (q11EdgeS004G020082P02AtanDown ^ 2) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P02AtanDown ^ 2)) = N3.frac (-37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P02AtanH3 = N3.frac (1461466633202751259301862523140767424816027323061) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aca93612688df473
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P02AtanH4 = N3.frac (1208895359968874371228645) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e61707512f2f5680
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-37228455922537583649 : Int) * (1208895359968874371228645 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-5000589735951271688901367930799262843602845 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH4) = N3.frac (-5000589735951271688901367930799262843602845) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-5000589735951271688901367930799262843602845 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1461466633202751259301862523140767424816027323061 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH4)) = N3.frac (1461466633202751259301862523140767424816027323061) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1461466633202751259301862523140767424816027323061 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1461466633202751259301862523140767424816027323061 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH4)) = q11EdgeS004G020082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P02AtanDown ^ 2) 3 2 q11EdgeS004G020082P02AtanH4 q11EdgeS004G020082P02AtanH3 q11EdgeS004G020082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bcf0840d5218e9d7 : q11EdgeS004G020082P02AtanH2 = N3.frac (12367657412718008066945524413895359287764768761715089621722547124877190487) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P02AtanH2_exact : hsum (-q11EdgeS004G020082P02AtanDown ^ 2) 2 4 = q11EdgeS004G020082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G020082P02AtanDown = N3.frac (-6101512593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6101512593 : Int) * (-6101512593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37228455922537583649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P02AtanDown ^ 2) = (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) := pow_two q11EdgeS004G020082P02AtanDown
  have hBridge8 : (q11EdgeS004G020082P02AtanDown ^ 2) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P02AtanDown ^ 2)) = N3.frac (-37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P02AtanH2 = N3.frac (12367657412718008066945524413895359287764768761715089621722547124877190487) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bcf0840d5218e9d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P02AtanH3 = N3.frac (1461466633202751259301862523140767424816027323061) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aca93612688df473
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-37228455922537583649 : Int) * (1461466633202751259301862523140767424816027323061 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-54408146136448027511618261014064605523703282848617025739256834229589 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH3) = N3.frac (-54408146136448027511618261014064605523703282848617025739256834229589) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-54408146136448027511618261014064605523703282848617025739256834229589 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12367657412718008066945524413895359287764768761715089621722547124877190487 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH3)) = N3.frac (12367657412718008066945524413895359287764768761715089621722547124877190487) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12367657412718008066945524413895359287764768761715089621722547124877190487 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12367657412718008066945524413895359287764768761715089621722547124877190487 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH3)) = q11EdgeS004G020082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P02AtanDown ^ 2) 2 3 q11EdgeS004G020082P02AtanH3 q11EdgeS004G020082P02AtanH2 q11EdgeS004G020082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_57e0a0abcf0fcb6c : q11EdgeS004G020082P02AtanH1 = N3.frac (74758164970865289631097947417754516456258067649098946602064808849251502604465646921345414434138971) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P02AtanH1_exact : hsum (-q11EdgeS004G020082P02AtanDown ^ 2) 1 5 = q11EdgeS004G020082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G020082P02AtanDown = N3.frac (-6101512593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6101512593 : Int) * (-6101512593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37228455922537583649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P02AtanDown ^ 2) = (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) := pow_two q11EdgeS004G020082P02AtanDown
  have hBridge8 : (q11EdgeS004G020082P02AtanDown ^ 2) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P02AtanDown ^ 2)) = N3.frac (-37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P02AtanH1 = N3.frac (74758164970865289631097947417754516456258067649098946602064808849251502604465646921345414434138971) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57e0a0abcf0fcb6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P02AtanH2 = N3.frac (12367657412718008066945524413895359287764768761715089621722547124877190487) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bcf0840d5218e9d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-37228455922537583649 : Int) * (12367657412718008066945524413895359287764768761715089621722547124877190487 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-460428788854417575937432726602518278863544461300115360549141508729265952257443152752869547063 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH2) = N3.frac (-460428788854417575937432726602518278863544461300115360549141508729265952257443152752869547063) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-460428788854417575937432726602518278863544461300115360549141508729265952257443152752869547063 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74758164970865289631097947417754516456258067649098946602064808849251502604465646921345414434138971 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH2)) = N3.frac (74758164970865289631097947417754516456258067649098946602064808849251502604465646921345414434138971) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74758164970865289631097947417754516456258067649098946602064808849251502604465646921345414434138971 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74758164970865289631097947417754516456258067649098946602064808849251502604465646921345414434138971 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH2)) = q11EdgeS004G020082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P02AtanDown ^ 2) 1 4 q11EdgeS004G020082P02AtanH2 q11EdgeS004G020082P02AtanH1 q11EdgeS004G020082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cc7034a361503379 : q11EdgeS004G020082P02AtanH0 = N3.frac (90377818022691978087418388128333084309794850257785198229053916114631430734170015716820766243335369004344018733059427839767) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P02AtanH0_exact : hsum (-q11EdgeS004G020082P02AtanDown ^ 2) 0 6 = q11EdgeS004G020082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G020082P02AtanDown = N3.frac (-6101512593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6101512593 : Int) * (-6101512593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37228455922537583649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P02AtanDown ^ 2) = (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) := pow_two q11EdgeS004G020082P02AtanDown
  have hBridge8 : (q11EdgeS004G020082P02AtanDown ^ 2) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P02AtanDown ^ 2)) = N3.frac (-37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P02AtanH0 = N3.frac (90377818022691978087418388128333084309794850257785198229053916114631430734170015716820766243335369004344018733059427839767) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc7034a361503379
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P02AtanH1 = N3.frac (74758164970865289631097947417754516456258067649098946602064808849251502604465646921345414434138971) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57e0a0abcf0fcb6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-37228455922537583649 : Int) * (74758164970865289631097947417754516456258067649098946602064808849251502604465646921345414434138971 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-927710349822550538782891772331291744852491237624720019161364291236036419426095216821121469455095912592285986734428393 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH1) = N3.frac (-927710349822550538782891772331291744852491237624720019161364291236036419426095216821121469455095912592285986734428393) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-927710349822550538782891772331291744852491237624720019161364291236036419426095216821121469455095912592285986734428393 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90377818022691978087418388128333084309794850257785198229053916114631430734170015716820766243335369004344018733059427839767 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH1)) = N3.frac (90377818022691978087418388128333084309794850257785198229053916114631430734170015716820766243335369004344018733059427839767) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90377818022691978087418388128333084309794850257785198229053916114631430734170015716820766243335369004344018733059427839767 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90377818022691978087418388128333084309794850257785198229053916114631430734170015716820766243335369004344018733059427839767 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P02AtanDown ^ 2)) * q11EdgeS004G020082P02AtanH1)) = q11EdgeS004G020082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P02AtanDown ^ 2) 0 5 q11EdgeS004G020082P02AtanH1 q11EdgeS004G020082P02AtanH0 q11EdgeS004G020082P02AtanH1_exact hBridge33
theorem q11EdgeS004G020082P02AtanP0_exact : (q11EdgeS004G020082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G020082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5000d9a408f9d966 : q11EdgeS004G020082P02AtanP1 = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P02AtanP1_exact : (q11EdgeS004G020082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G020082P02AtanP1 = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5000d9a408f9d966
  have hBridge2 : q11EdgeS004G020082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P02AtanDown = N3.frac (-6101512593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6101512593 : Int) * (-6101512593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37228455922537583649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P02AtanDown ^ 2) = (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) := pow_two q11EdgeS004G020082P02AtanDown
  have hBridge10 : (q11EdgeS004G020082P02AtanDown ^ 2) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (37228455922537583649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37228455922537583649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P02AtanP0 * (q11EdgeS004G020082P02AtanDown ^ 2)) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37228455922537583649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (37228455922537583649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P02AtanP0 * (q11EdgeS004G020082P02AtanDown ^ 2)) = q11EdgeS004G020082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P02AtanDown ^ 2) 0 q11EdgeS004G020082P02AtanP0 q11EdgeS004G020082P02AtanP1 q11EdgeS004G020082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_843516b8355f0c27 : q11EdgeS004G020082P02AtanP2 = N3.frac (1385957930376323688446657834935672155201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P02AtanP2_exact : (q11EdgeS004G020082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G020082P02AtanP2 = N3.frac (1385957930376323688446657834935672155201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_843516b8355f0c27
  have hBridge2 : q11EdgeS004G020082P02AtanP1 = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5000d9a408f9d966
  have hBridge3 : q11EdgeS004G020082P02AtanDown = N3.frac (-6101512593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6101512593 : Int) * (-6101512593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37228455922537583649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P02AtanDown ^ 2) = (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) := pow_two q11EdgeS004G020082P02AtanDown
  have hBridge10 : (q11EdgeS004G020082P02AtanDown ^ 2) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37228455922537583649 : Int) * (37228455922537583649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1385957930376323688446657834935672155201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P02AtanP1 * (q11EdgeS004G020082P02AtanDown ^ 2)) = N3.frac (1385957930376323688446657834935672155201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1385957930376323688446657834935672155201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1385957930376323688446657834935672155201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P02AtanP1 * (q11EdgeS004G020082P02AtanDown ^ 2)) = q11EdgeS004G020082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P02AtanDown ^ 2) 1 q11EdgeS004G020082P02AtanP1 q11EdgeS004G020082P02AtanP2 q11EdgeS004G020082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c7ba08d434f82fe8 : q11EdgeS004G020082P02AtanP3 = N3.frac (51597073721506379629313053887758915996102329867782647908449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P02AtanP3_exact : (q11EdgeS004G020082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G020082P02AtanP3 = N3.frac (51597073721506379629313053887758915996102329867782647908449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c7ba08d434f82fe8
  have hBridge2 : q11EdgeS004G020082P02AtanP2 = N3.frac (1385957930376323688446657834935672155201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_843516b8355f0c27
  have hBridge3 : q11EdgeS004G020082P02AtanDown = N3.frac (-6101512593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6101512593 : Int) * (-6101512593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37228455922537583649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P02AtanDown ^ 2) = (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) := pow_two q11EdgeS004G020082P02AtanDown
  have hBridge10 : (q11EdgeS004G020082P02AtanDown ^ 2) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1385957930376323688446657834935672155201 : Int) * (37228455922537583649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (51597073721506379629313053887758915996102329867782647908449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P02AtanP2 * (q11EdgeS004G020082P02AtanDown ^ 2)) = N3.frac (51597073721506379629313053887758915996102329867782647908449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51597073721506379629313053887758915996102329867782647908449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (51597073721506379629313053887758915996102329867782647908449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P02AtanP2 * (q11EdgeS004G020082P02AtanDown ^ 2)) = q11EdgeS004G020082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P02AtanDown ^ 2) 2 q11EdgeS004G020082P02AtanP2 q11EdgeS004G020082P02AtanP3 q11EdgeS004G020082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e7e5148e11ae7030 : q11EdgeS004G020082P02AtanP4 = N3.frac (1920879384773022500640609135137548918395711385777719555803863371286484231350401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P02AtanP4_exact : (q11EdgeS004G020082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G020082P02AtanP4 = N3.frac (1920879384773022500640609135137548918395711385777719555803863371286484231350401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e7e5148e11ae7030
  have hBridge2 : q11EdgeS004G020082P02AtanP3 = N3.frac (51597073721506379629313053887758915996102329867782647908449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c7ba08d434f82fe8
  have hBridge3 : q11EdgeS004G020082P02AtanDown = N3.frac (-6101512593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6101512593 : Int) * (-6101512593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37228455922537583649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P02AtanDown ^ 2) = (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) := pow_two q11EdgeS004G020082P02AtanDown
  have hBridge10 : (q11EdgeS004G020082P02AtanDown ^ 2) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51597073721506379629313053887758915996102329867782647908449 : Int) * (37228455922537583649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1920879384773022500640609135137548918395711385777719555803863371286484231350401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P02AtanP3 * (q11EdgeS004G020082P02AtanDown ^ 2)) = N3.frac (1920879384773022500640609135137548918395711385777719555803863371286484231350401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1920879384773022500640609135137548918395711385777719555803863371286484231350401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1920879384773022500640609135137548918395711385777719555803863371286484231350401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P02AtanP3 * (q11EdgeS004G020082P02AtanDown ^ 2)) = q11EdgeS004G020082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P02AtanDown ^ 2) 3 q11EdgeS004G020082P02AtanP3 q11EdgeS004G020082P02AtanP4 q11EdgeS004G020082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ae4e5a701513781a : q11EdgeS004G020082P02AtanP5 = N3.frac (71511373508533579488768290423352264812063493943726539925638779976956898640610084182995030767193249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P02AtanP5_exact : (q11EdgeS004G020082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G020082P02AtanP5 = N3.frac (71511373508533579488768290423352264812063493943726539925638779976956898640610084182995030767193249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ae4e5a701513781a
  have hBridge2 : q11EdgeS004G020082P02AtanP4 = N3.frac (1920879384773022500640609135137548918395711385777719555803863371286484231350401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e7e5148e11ae7030
  have hBridge3 : q11EdgeS004G020082P02AtanDown = N3.frac (-6101512593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6101512593 : Int) * (-6101512593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37228455922537583649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P02AtanDown ^ 2) = (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) := pow_two q11EdgeS004G020082P02AtanDown
  have hBridge10 : (q11EdgeS004G020082P02AtanDown ^ 2) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1920879384773022500640609135137548918395711385777719555803863371286484231350401 : Int) * (37228455922537583649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (71511373508533579488768290423352264812063493943726539925638779976956898640610084182995030767193249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P02AtanP4 * (q11EdgeS004G020082P02AtanDown ^ 2)) = N3.frac (71511373508533579488768290423352264812063493943726539925638779976956898640610084182995030767193249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71511373508533579488768290423352264812063493943726539925638779976956898640610084182995030767193249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (71511373508533579488768290423352264812063493943726539925638779976956898640610084182995030767193249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P02AtanP4 * (q11EdgeS004G020082P02AtanDown ^ 2)) = q11EdgeS004G020082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P02AtanDown ^ 2) 4 q11EdgeS004G020082P02AtanP4 q11EdgeS004G020082P02AtanP5 q11EdgeS004G020082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0a7b74c5e5d5fdf8 : q11EdgeS004G020082P02AtanP6 = N3.frac (2662258016622564199970213008397668122116054863479420832337174392057365160731694863682282193502779366441165594285585601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G020082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P02AtanP6_exact : (q11EdgeS004G020082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G020082P02AtanP6 = N3.frac (2662258016622564199970213008397668122116054863479420832337174392057365160731694863682282193502779366441165594285585601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0a7b74c5e5d5fdf8
  have hBridge2 : q11EdgeS004G020082P02AtanP5 = N3.frac (71511373508533579488768290423352264812063493943726539925638779976956898640610084182995030767193249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ae4e5a701513781a
  have hBridge3 : q11EdgeS004G020082P02AtanDown = N3.frac (-6101512593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6101512593 : Int) * (-6101512593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37228455922537583649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P02AtanDown ^ 2) = (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanDown) := pow_two q11EdgeS004G020082P02AtanDown
  have hBridge10 : (q11EdgeS004G020082P02AtanDown ^ 2) = N3.frac (37228455922537583649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71511373508533579488768290423352264812063493943726539925638779976956898640610084182995030767193249 : Int) * (37228455922537583649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2662258016622564199970213008397668122116054863479420832337174392057365160731694863682282193502779366441165594285585601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P02AtanP5 * (q11EdgeS004G020082P02AtanDown ^ 2)) = N3.frac (2662258016622564199970213008397668122116054863479420832337174392057365160731694863682282193502779366441165594285585601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2662258016622564199970213008397668122116054863479420832337174392057365160731694863682282193502779366441165594285585601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2662258016622564199970213008397668122116054863479420832337174392057365160731694863682282193502779366441165594285585601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P02AtanP5 * (q11EdgeS004G020082P02AtanDown ^ 2)) = q11EdgeS004G020082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P02AtanDown ^ 2) 5 q11EdgeS004G020082P02AtanP5 q11EdgeS004G020082P02AtanP6 q11EdgeS004G020082P02AtanP5_exact hBridge19
def q11EdgeS004G020082P02AtanSeries : QI := ⟨((-8666472622209293064510194169737807727284875782968094654723413013963441853830633514259259718060228809771935925022661378090119938102608933292757821996850168083 : Rat) / (455 * 2 ^ 520)), ((-8666472620788897474116417703322114930732340598267636757116696064397721498211188632756639578643230243415773706795579703605298948746286761659453595380820000493 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS004G020082P02AtanShifted : QI := ⟨((68228838419427842290317116338578182279347143820801682948433706045965219369308770409956042851639543757942028043247005649237963415914811246914615848438032041572059632211110237 : Rat) / (43392181396484375 * 2 ^ 520)), ((13645767683912660353967115855264758436664543617380159947355341548707744235805126528403625623810726693601460352158265772672569716801848893113787684589453593526687633523754119 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS004G020082P02AtanPositive : QI := ⟨((33144884797825717282341911675776450567233300451169186634236137899115724762547806103128911644269853814452432225615174822095570112409731097607634076983505889591463719470480249 : Rat) / (8678436279296875 * 2 ^ 520)), ((165724423989264045891972717679924235015570077177973328766652977258626922862063341533948513927445422243563378791624340520354562450782108622847089885290954300938329372786644643 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS004G020082P02AtanValue : QI := ⟨((1223424338853 : Rat) / 1099511627776), ((1223424338855 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_04ea518f1fb77693 : q11EdgeS004G020082P02AtanSeries.lo = N3.frac (-8666472622209293064510194169737807727284875782968094654723413013963441853830633514259259718060228809771935925022661378090119938102608933292757821996850168083) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea50ba13901ce3ec : q11EdgeS004G020082P02AtanSeries.hi = N3.frac (-8666472620788897474116417703322114930732340598267636757116696064397721498211188632756639578643230243415773706795579703605298948746286761659453595380820000493) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P02AtanSeries_exact : atser q11EdgeS004G020082P02AtanRatio = q11EdgeS004G020082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G020082P02AtanRatio q11EdgeS004G020082P02AtanDown q11EdgeS004G020082P02AtanUp q11EdgeS004G020082P02AtanH0 q11EdgeS004G020082P02AtanP6 q11EdgeS004G020082P02AtanSeries
    q11EdgeS004G020082P02AtanDown_exact q11EdgeS004G020082P02AtanUp_exact q11EdgeS004G020082P02AtanH0_exact q11EdgeS004G020082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P02AtanDown = N3.frac (-6101512593) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G020082P02AtanUp = N3.frac (-381344537) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G020082P02AtanH0 = N3.frac (90377818022691978087418388128333084309794850257785198229053916114631430734170015716820766243335369004344018733059427839767) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc7034a361503379
  have hBridge7 : q11EdgeS004G020082P02AtanP6 = N3.frac (2662258016622564199970213008397668122116054863479420832337174392057365160731694863682282193502779366441165594285585601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0a7b74c5e5d5fdf8
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-6101512593 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6101512592 rfl
  have hBridge11 : q11EdgeS004G020082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-6101512593 : Int) * (90377818022691978087418388128333084309794850257785198229053916114631430734170015716820766243335369004344018733059427839767 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (-551441394793317464060463350024786014014743992094425683283573767649389306178145586299189827157620056302306902003990004381713136685831 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanH0) = N3.frac (-551441394793317464060463350024786014014743992094425683283573767649389306178145586299189827157620056302306902003990004381713136685831) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G020082P02AtanDown) = N3.frac (6101512593) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6101512593) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6101512593 : Int) * (2662258016622564199970213008397668122116054863479420832337174392057365160731694863682282193502779366441165594285585601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (16243800814237778794069224895630786798925770556998582004851811175175132706603905304990863154636871084841333467131829382880973393 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G020082P02AtanDown) * q11EdgeS004G020082P02AtanP6) = N3.frac (16243800814237778794069224895630786798925770556998582004851811175175132706603905304990863154636871084841333467131829382880973393) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16243800814237778794069224895630786798925770556998582004851811175175132706603905304990863154636871084841333467131829382880973393 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (16243800814237778794069224895630786798925770556998582004851811175175132706603905304990863154636871084841333467131829382880973393 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G020082P02AtanDown) * q11EdgeS004G020082P02AtanP6) / (13 : Rat)) = N3.frac (16243800814237778794069224895630786798925770556998582004851811175175132706603905304990863154636871084841333467131829382880973393) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-551441394793317464060463350024786014014743992094425683283573767649389306178145586299189827157620056302306902003990004381713136685831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (16243800814237778794069224895630786798925770556998582004851811175175132706603905304990863154636871084841333467131829382880973393 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-8666472622209293064510194169737807727284875782968094654723413013963441853830633514259259718060228809771935925022661378090119938102608933292757821996850168083 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanH0) - (((-q11EdgeS004G020082P02AtanDown) * q11EdgeS004G020082P02AtanP6) / (13 : Rat))) = N3.frac (-8666472622209293064510194169737807727284875782968094654723413013963441853830633514259259718060228809771935925022661378090119938102608933292757821996850168083) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-551441394793317464060463350024786014014743992094425683283573767649389306178145586299189827157620056302306902003990004381713136685831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (16243800814237778794069224895630786798925770556998582004851811175175132706603905304990863154636871084841333467131829382880973393 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-8666472622209293064510194168600741670288231267383248912029257938038637914840732773919632935797969520309662553673300957265538962163715590593529765195182030573 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanH0) + (((-q11EdgeS004G020082P02AtanDown) * q11EdgeS004G020082P02AtanP6) / (13 : Rat))) = N3.frac (-8666472622209293064510194168600741670288231267383248912029257938038637914840732773919632935797969520309662553673300957265538962163715590593529765195182030573) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-381344537 : Int) * 1099511627776 - (-6101512593 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G020082P02AtanUp - q11EdgeS004G020082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-8666472622209293064510194168600741670288231267383248912029257938038637914840732773919632935797969520309662553673300957265538962163715590593529765195182030573 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-8666472620788897474116417703322114930732340598267636757116696064397721498211188632756639578643230243415773706795579703605298948746286761659453595380820000493 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanH0) + (((-q11EdgeS004G020082P02AtanDown) * q11EdgeS004G020082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P02AtanUp - q11EdgeS004G020082P02AtanDown)) = N3.frac (-8666472620788897474116417703322114930732340598267636757116696064397721498211188632756639578643230243415773706795579703605298948746286761659453595380820000493) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G020082P02AtanSeries.lo = N3.frac (-8666472622209293064510194169737807727284875782968094654723413013963441853830633514259259718060228809771935925022661378090119938102608933292757821996850168083) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04ea518f1fb77693
  have hBridge53 : q11EdgeS004G020082P02AtanSeries.hi = N3.frac (-8666472620788897474116417703322114930732340598267636757116696064397721498211188632756639578643230243415773706795579703605298948746286761659453595380820000493) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea50ba13901ce3ec
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-8666472622209293064510194169737807727284875782968094654723413013963441853830633514259259718060228809771935925022661378090119938102608933292757821996850168083 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (-8666472622209293064510194169737807727284875782968094654723413013963441853830633514259259718060228809771935925022661378090119938102608933292757821996850168083 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanH0) - (((-q11EdgeS004G020082P02AtanDown) * q11EdgeS004G020082P02AtanP6) / (13 : Rat))) = q11EdgeS004G020082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-8666472620788897474116417703322114930732340598267636757116696064397721498211188632756639578643230243415773706795579703605298948746286761659453595380820000493 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (-8666472620788897474116417703322114930732340598267636757116696064397721498211188632756639578643230243415773706795579703605298948746286761659453595380820000493 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G020082P02AtanDown * q11EdgeS004G020082P02AtanH0) + (((-q11EdgeS004G020082P02AtanDown) * q11EdgeS004G020082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P02AtanUp - q11EdgeS004G020082P02AtanDown)) = q11EdgeS004G020082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7d1280420c4cc534 : q11EdgeS004G020082P02AtanShifted.lo = N3.frac (68228838419427842290317116338578182279347143820801682948433706045965219369308770409956042851639543757942028043247005649237963415914811246914615848438032041572059632211110237) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a733eac2cabd4317 : q11EdgeS004G020082P02AtanShifted.hi = N3.frac (13645767683912660353967115855264758436664543617380159947355341548707744235805126528403625623810726693601460352158265772672569716801848893113787684589453593526687633523754119) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P02AtanShifted_exact : atanS q11EdgeS004G020082P02AtanReduced = q11EdgeS004G020082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G020082P02AtanReduced q11EdgeS004G020082P02AtanRatio q11EdgeS004G020082P02AtanIndex q11EdgeS004G020082P02AtanSeries q11EdgeS004G020082P02AtanShifted
    q11EdgeS004G020082P02AtanIndex_exact q11EdgeS004G020082P02AtanRatio_exact q11EdgeS004G020082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G020082P02AtanSeries.lo = N3.frac (-8666472622209293064510194169737807727284875782968094654723413013963441853830633514259259718060228809771935925022661378090119938102608933292757821996850168083) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04ea518f1fb77693
  have hBridge9 : q11EdgeS004G020082P02AtanSeries.hi = N3.frac (-8666472620788897474116417703322114930732340598267636757116696064397721498211188632756639578643230243415773706795579703605298948746286761659453595380820000493) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea50ba13901ce3ec
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((463647609000806116214 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (-8666472622209293064510194169737807727284875782968094654723413013963441853830633514259259718060228809771935925022661378090119938102608933292757821996850168083 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (68228838419427842290317116338578182279347143820801682948433706045965219369308770409956042851639543757942028043247005649237963415914811246914615848438032041572059632211110237 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G020082P02AtanSeries.lo) = N3.frac (68228838419427842290317116338578182279347143820801682948433706045965219369308770409956042851639543757942028043247005649237963415914811246914615848438032041572059632211110237) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt18 : ((463647609000806116215 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (-8666472620788897474116417703322114930732340598267636757116696064397721498211188632756639578643230243415773706795579703605298948746286761659453595380820000493 : Int) * 1000000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (13645767683912660353967115855264758436664543617380159947355341548707744235805126528403625623810726693601460352158265772672569716801848893113787684589453593526687633523754119 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G020082P02AtanSeries.hi) = N3.frac (13645767683912660353967115855264758436664543617380159947355341548707744235805126528403625623810726693601460352158265772672569716801848893113787684589453593526687633523754119) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G020082P02AtanShifted.lo = N3.frac (68228838419427842290317116338578182279347143820801682948433706045965219369308770409956042851639543757942028043247005649237963415914811246914615848438032041572059632211110237) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d1280420c4cc534
  have hBridge21 : q11EdgeS004G020082P02AtanShifted.hi = N3.frac (13645767683912660353967115855264758436664543617380159947355341548707744235805126528403625623810726693601460352158265772672569716801848893113787684589453593526687633523754119) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a733eac2cabd4317
  have hInt22 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (68228838419427842290317116338578182279347143820801682948433706045965219369308770409956042851639543757942028043247005649237963415914811246914615848438032041572059632211110237 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (68228838419427842290317116338578182279347143820801682948433706045965219369308770409956042851639543757942028043247005649237963415914811246914615848438032041572059632211110237 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G020082P02AtanSeries.lo) = q11EdgeS004G020082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt27 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt28 : (13645767683912660353967115855264758436664543617380159947355341548707744235805126528403625623810726693601460352158265772672569716801848893113787684589453593526687633523754119 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (13645767683912660353967115855264758436664543617380159947355341548707744235805126528403625623810726693601460352158265772672569716801848893113787684589453593526687633523754119 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G020082P02AtanSeries.hi) = q11EdgeS004G020082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G020082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_591a72c24bf93451 : q11EdgeS004G020082P02AtanPositive.lo = N3.frac (33144884797825717282341911675776450567233300451169186634236137899115724762547806103128911644269853814452432225615174822095570112409731097607634076983505889591463719470480249) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3361e6579f56dd15 : q11EdgeS004G020082P02AtanPositive.hi = N3.frac (165724423989264045891972717679924235015570077177973328766652977258626922862063341533948513927445422243563378791624340520354562450782108622847089885290954300938329372786644643) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P02AtanPositive_exact : atanP q11EdgeS004G020082P02AtanMagnitude = q11EdgeS004G020082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G020082P02AtanMagnitude q11EdgeS004G020082P02AtanReduced q11EdgeS004G020082P02AtanShifted q11EdgeS004G020082P02AtanPositive
    q11EdgeS004G020082P02AtanReduced_exact q11EdgeS004G020082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P02AtanMagnitude = N3.frac (9039369201607383880789) (4457155457550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt7 : (1 : Int) * 4457155457550000000000 < (9039369201607383880789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4582213744057383880788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G020082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G020082P02AtanShifted.lo = N3.frac (68228838419427842290317116338578182279347143820801682948433706045965219369308770409956042851639543757942028043247005649237963415914811246914615848438032041572059632211110237) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d1280420c4cc534
  have hBridge24 : q11EdgeS004G020082P02AtanShifted.hi = N3.frac (13645767683912660353967115855264758436664543617380159947355341548707744235805126528403625623810726693601460352158265772672569716801848893113787684589453593526687633523754119) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a733eac2cabd4317
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) - (13645767683912660353967115855264758436664543617380159947355341548707744235805126528403625623810726693601460352158265772672569716801848893113787684589453593526687633523754119 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (33144884797825717282341911675776450567233300451169186634236137899115724762547806103128911644269853814452432225615174822095570112409731097607634076983505889591463719470480249 : Int) * 100000000000000000000 * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P02AtanShifted.hi) = N3.frac (33144884797825717282341911675776450567233300451169186634236137899115724762547806103128911644269853814452432225615174822095570112409731097607634076983505889591463719470480249) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (68228838419427842290317116338578182279347143820801682948433706045965219369308770409956042851639543757942028043247005649237963415914811246914615848438032041572059632211110237 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (165724423989264045891972717679924235015570077177973328766652977258626922862063341533948513927445422243563378791624340520354562450782108622847089885290954300938329372786644643 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P02AtanShifted.lo) = N3.frac (165724423989264045891972717679924235015570077177973328766652977258626922862063341533948513927445422243563378791624340520354562450782108622847089885290954300938329372786644643) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G020082P02AtanPositive.lo = N3.frac (33144884797825717282341911675776450567233300451169186634236137899115724762547806103128911644269853814452432225615174822095570112409731097607634076983505889591463719470480249) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_591a72c24bf93451
  have hBridge46 : q11EdgeS004G020082P02AtanPositive.hi = N3.frac (165724423989264045891972717679924235015570077177973328766652977258626922862063341533948513927445422243563378791624340520354562450782108622847089885290954300938329372786644643) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3361e6579f56dd15
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (33144884797825717282341911675776450567233300451169186634236137899115724762547806103128911644269853814452432225615174822095570112409731097607634076983505889591463719470480249 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (33144884797825717282341911675776450567233300451169186634236137899115724762547806103128911644269853814452432225615174822095570112409731097607634076983505889591463719470480249 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P02AtanShifted.hi) = q11EdgeS004G020082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (165724423989264045891972717679924235015570077177973328766652977258626922862063341533948513927445422243563378791624340520354562450782108622847089885290954300938329372786644643 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (165724423989264045891972717679924235015570077177973328766652977258626922862063341533948513927445422243563378791624340520354562450782108622847089885290954300938329372786644643 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P02AtanShifted.lo) = q11EdgeS004G020082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G020082P02AtanValue_exact : atanI q11EdgeS004G020082P02AtanArgument = q11EdgeS004G020082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G020082P02AtanArgument q11EdgeS004G020082P02AtanMagnitude q11EdgeS004G020082P02AtanPositive q11EdgeS004G020082P02AtanValue
    q11EdgeS004G020082P02AtanMagnitude_exact q11EdgeS004G020082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P02AtanArgument = N3.frac (9039369201607383880789) (4457155457550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt7 : (0 : Int) * 4457155457550000000000 ≤ (9039369201607383880789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9039369201607383880789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G020082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P02AtanPositive.lo = N3.frac (33144884797825717282341911675776450567233300451169186634236137899115724762547806103128911644269853814452432225615174822095570112409731097607634076983505889591463719470480249) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_591a72c24bf93451
  have hBridge10 : q11EdgeS004G020082P02AtanPositive.hi = N3.frac (165724423989264045891972717679924235015570077177973328766652977258626922862063341533948513927445422243563378791624340520354562450782108622847089885290954300938329372786644643) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3361e6579f56dd15
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1223424338853 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (33144884797825717282341911675776450567233300451169186634236137899115724762547806103128911644269853814452432225615174822095570112409731097607634076983505889591463719470480249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21441204308093479818694372518352405921528302544020449339628845039386700173956313578954812077469871915976527795621979250294993563632598531271502299879085029435163358447796224 rfl
  have hInt13 : (33144884797825717282341911675776450567233300451169186634236137899115724762547806103128911644269853814452432225615174822095570112409731097607634076983505889591463719470480249 : Int) * 1099511627776 < ((1223424338853 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8346650223761411198425653722778746363643140074971440244669106410288117373326224870482945762695855914096541029938817395888883470934958545513787301184236570564836641552203775 rfl
  have hBridge14 : (rdn q11EdgeS004G020082P02AtanPositive.lo) = N3.frac (1223424338853) 1099511627776 := root129_rdn_cert (1223424338853 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1223424338855 : Int)-1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) < (165724423989264045891972717679924235015570077177973328766652977258626922862063341533948513927445422243563378791624340520354562450782108622847089885290954300938329372786644643 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 107206022523030171940935970375714991643649471646370732624575539379165933798443344797170090935747121688575097442308205276446033884490253851764063447243460862676768578200403967 rfl
  have hInt17 : (165724423989264045891972717679924235015570077177973328766652977258626922862063341533948513927445422243563378791624340520354562450782108622847089885290954300938329372786644643 : Int) * 1099511627776 ≤ (1223424338855 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41733250136244283144664160829940769782207741448588715296914217869208153937969347450018698265081517461790246685495777954473351288347531532162384558073147137323231421799596032 rfl
  have hBridge18 : (rup q11EdgeS004G020082P02AtanPositive.hi) = N3.frac (1223424338855) 1099511627776 := root129_rup_cert (1223424338855 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G020082P02AtanValue.lo = N3.frac (1223424338853) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G020082P02AtanValue.hi = N3.frac (1223424338855) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1223424338853 : Int) * 1099511627776 = (1223424338853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G020082P02AtanPositive.lo) = q11EdgeS004G020082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1223424338855 : Int) * 1099511627776 = (1223424338855 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G020082P02AtanPositive.hi) = q11EdgeS004G020082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G020082P02 : EV := ⟨⟨((187338825477 : Rat) / 1099511627776), ((23417353187 : Rat) / 137438953472)⟩, ⟨((615588576001 : Rat) / 1099511627776), ((615588576011 : Rat) / 1099511627776)⟩, ⟨((1223424338853 : Rat) / 1099511627776), ((1223424338855 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G020082P02AtU_exact : edge q11EdgeS004G020082P02U q11EdgeS004G020082Y = q11EdgeS004G020082P02 := by
  refine q11Edge082_exact q11EdgeS004G020082P02U q11EdgeS004G020082Y q11EdgeS004G020082P02LogArgument q11EdgeS004G020082P02AtanArgument q11EdgeS004G020082P02LogValue q11EdgeS004G020082P02AtanValue q11EdgeS004G020082P02
    q11EdgeS004G020082P02LogArgument_exact q11EdgeS004G020082P02AtanArgument_exact q11EdgeS004G020082P02LogValue_exact q11EdgeS004G020082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P02U = N3.frac (9039369201607383880789) (5757660409708729805000) := rfl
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
  have hInt18 : (0 : Int) * 5757660409708729805000 ≤ (9039369201607383880789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9039369201607383880789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G020082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1151532081941745961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151532081941745960 rfl
  have hInt22 : (0 : Int) * 1151532081941745961 ≤ (891431091510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891431091510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G020082P02LogValue.lo = N3.frac (615588576001) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G020082P02LogValue.hi = N3.frac (615588576011) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (615588576001 : Int) * (1099511627776 : Int) = (615588576001 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P02LogValue.lo) = N3.frac (615588576001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (615588576011 : Int) * (1099511627776 : Int) = (615588576011 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P02LogValue.hi) = N3.frac (615588576011) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G020082P02AtanValue.lo = N3.frac (1223424338853) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G020082P02AtanValue.hi = N3.frac (1223424338855) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((615588576001 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-483923051775 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P02LogValue.lo) - (1 : Rat)) = N3.frac (-483923051775) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (253224582770411063277316682547200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9039369201607383880789 : Int) * (-483923051775 : Int) * (253224582770411063277316682547200 : Int) = (-174974365206511617718614226994019 : Int) * 5757660409708729805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P02LogValue.lo) - (1 : Rat))) = N3.frac (-174974365206511617718614226994019) (253224582770411063277316682547200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (891431091510000000 : Int) * (1223424338853 : Int) * (9891585264469182159270182912 : Int) = (8520300732528358526859609375 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G020082Y * q11EdgeS004G020082P02AtanValue.lo) = N3.frac (8520300732528358526859609375) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (253224582770411063277316682547200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (253224582770411063277316682547200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-174974365206511617718614226994019 : Int) * 9891585264469182159270182912 + (8520300732528358526859609375 : Int) * 253224582770411063277316682547200) * (253224582770411063277316682547200 : Int) = (43145333546214360568991773005981 : Int) * 253224582770411063277316682547200 * 9891585264469182159270182912 := rfl
  have hBridge57 : ((q11EdgeS004G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P02AtanValue.lo)) = N3.frac (43145333546214360568991773005981) (253224582770411063277316682547200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((615588576011 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-483923051765 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P02LogValue.hi) - (1 : Rat)) = N3.frac (-483923051765) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1266122913852055316386583412736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9039369201607383880789 : Int) * (-483923051765 : Int) * (1266122913852055316386583412736000 : Int) = (-874871826014479350189856367208517 : Int) * 5757660409708729805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P02LogValue.hi) - (1 : Rat))) = N3.frac (-874871826014479350189856367208517) (1266122913852055316386583412736000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (891431091510000000 : Int) * (1223424338855 : Int) * (9891585264469182159270182912 : Int) = (8520300732542287137664453125 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G020082Y * q11EdgeS004G020082P02AtanValue.hi) = N3.frac (8520300732542287137664453125) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1266122913852055316386583412736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1266122913852055316386583412736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-874871826014479350189856367208517 : Int) * 9891585264469182159270182912 + (8520300732542287137664453125 : Int) * 1266122913852055316386583412736000) * (1266122913852055316386583412736000 : Int) = (215726667750933403431193632791483 : Int) * 1266122913852055316386583412736000 * 9891585264469182159270182912 := rfl
  have hBridge77 : ((q11EdgeS004G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P02AtanValue.hi)) = N3.frac (215726667750933403431193632791483) (1266122913852055316386583412736000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (253224582770411063277316682547200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (187338825477 : Int) * 253224582770411063277316682547200 ≤ (43145333546214360568991773005981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224430768979900244387953278713856 rfl
  have hInt80 : (43145333546214360568991773005981 : Int) * 1099511627776 < ((187338825477 : Int)+1) * 253224582770411063277316682547200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28793813790510818889363403833343 rfl
  have hBridge81 : (rdn ((q11EdgeS004G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P02AtanValue.lo))) = N3.frac (187338825477) 1099511627776 := root129_rdn_cert (187338825477 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1266122913852055316386583412736000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((187338825496 : Int)-1) * 1266122913852055316386583412736000 < (215726667750933403431193632791483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170002186370250887399219614711807 rfl
  have hInt84 : (215726667750933403431193632791483 : Int) * 1099511627776 ≤ (187338825496 : Int) * 1266122913852055316386583412736000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1096120727481804428987363798024192 rfl
  have hBridge85 : (rup ((q11EdgeS004G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P02AtanValue.hi))) = N3.frac (187338825496) 1099511627776 := root129_rup_cert (187338825496 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G020082P02.g.lo = N3.frac (187338825477) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (187338825477 : Int) * 1099511627776 = (187338825477 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P02AtanValue.lo))) = q11EdgeS004G020082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G020082P02.g.hi = N3.frac (23417353187) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (187338825496 : Int) * 137438953472 = (23417353187 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P02AtanValue.hi))) = q11EdgeS004G020082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G020082P02.l.lo = N3.frac (615588576001) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (615588576001 : Int) * 1099511627776 = (615588576001 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P02LogValue.lo) = q11EdgeS004G020082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G020082P02.l.hi = N3.frac (615588576011) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (615588576011 : Int) * 1099511627776 = (615588576011 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P02LogValue.hi) = q11EdgeS004G020082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G020082P02.a.lo = N3.frac (1223424338853) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1223424338853 : Int) * 1099511627776 = (1223424338853 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G020082P02AtanValue.lo = q11EdgeS004G020082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G020082P02.a.hi = N3.frac (1223424338855) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1223424338855 : Int) * 1099511627776 = (1223424338855 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G020082P02AtanValue.hi = q11EdgeS004G020082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G020082P02_exact : edge (q11EdgeS004G020082X - pinnedEdge 2) q11EdgeS004G020082Y = q11EdgeS004G020082P02 := by
  rw [q11EdgeS004G020082P02U_exact]
  exact q11EdgeS004G020082P02AtU_exact

end Li2Lean.P0.Q11Data
end
