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
def q11EdgeS004G020082P04U : Rat := ((7599954099180201429539 : Rat) / 5757660409708729805000)
def q11EdgeS004G020082P04LogArgument : Rat := ((77625537082413696839176138015929899181752521 : Rat) / 33150653393527298359355878426495338025000000)
def q11EdgeS004G020082P04AtanArgument : Rat := ((7599954099180201429539 : Rat) / 4457155457550000000000)
theorem q11EdgeS004G020082P04U_exact : q11EdgeS004G020082X - pinnedEdge 4 = q11EdgeS004G020082P04U := by
  have hBridge1 : q11EdgeS004G020082X = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11918199406461748783289 : Int) * 32 - (24 : Int) * 5757660409708729805000) * (5757660409708729805000 : Int) = (7599954099180201429539 : Int) * 5757660409708729805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G020082X - pinnedEdge 4) = N3.frac (7599954099180201429539) (5757660409708729805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G020082P04U = N3.frac (7599954099180201429539) (5757660409708729805000) := rfl
  have hInt9 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7599954099180201429539 : Int) * 5757660409708729805000 = (7599954099180201429539 : Int) * 5757660409708729805000 := rfl
  have hBridge12 : (q11EdgeS004G020082X - pinnedEdge 4) = q11EdgeS004G020082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G020082P04LogArgument_exact : q11EdgeS004G020082P04U ^ 2 + q11EdgeS004G020082Y ^ 2 = q11EdgeS004G020082P04LogArgument := by
  have hBridge1 : q11EdgeS004G020082P04U = N3.frac (7599954099180201429539) (5757660409708729805000) := rfl
  have hInt2 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7599954099180201429539 : Int) * (7599954099180201429539 : Int) * (33150653393527298359355878426495338025000000 : Int) = (57759302309645946987173638015929899181752521 : Int) * 5757660409708729805000 * 5757660409708729805000 := rfl
  have hBridge6 : (q11EdgeS004G020082P04U * q11EdgeS004G020082P04U) = N3.frac (57759302309645946987173638015929899181752521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P04U ^ 2) = (q11EdgeS004G020082P04U * q11EdgeS004G020082P04U) := pow_two q11EdgeS004G020082P04U
  have hBridge8 : (q11EdgeS004G020082P04U ^ 2) = N3.frac (57759302309645946987173638015929899181752521) (33150653393527298359355878426495338025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((57759302309645946987173638015929899181752521 : Int) * 1326026135741091934374235137059813521 + (794649390910709994080100000000000000 : Int) * 33150653393527298359355878426495338025000000) * (33150653393527298359355878426495338025000000 : Int) = (77625537082413696839176138015929899181752521 : Int) * 33150653393527298359355878426495338025000000 * 1326026135741091934374235137059813521 := rfl
  have hBridge21 : ((q11EdgeS004G020082P04U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = N3.frac (77625537082413696839176138015929899181752521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G020082P04LogArgument = N3.frac (77625537082413696839176138015929899181752521) (33150653393527298359355878426495338025000000) := rfl
  have hInt23 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77625537082413696839176138015929899181752521 : Int) * 33150653393527298359355878426495338025000000 = (77625537082413696839176138015929899181752521 : Int) * 33150653393527298359355878426495338025000000 := rfl
  have hBridge26 : ((q11EdgeS004G020082P04U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = q11EdgeS004G020082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G020082P04AtanArgument_exact : q11EdgeS004G020082P04U / q11EdgeS004G020082Y = q11EdgeS004G020082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G020082P04U = N3.frac (7599954099180201429539) (5757660409708729805000) := rfl
  have hBridge2 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891431091510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7599954099180201429539 : Int) * 1151532081941745961 * (4457155457550000000000 : Int) = (7599954099180201429539 : Int) * 5757660409708729805000 * (891431091510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G020082P04U / q11EdgeS004G020082Y) = N3.frac (7599954099180201429539) (4457155457550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G020082P04AtanArgument = N3.frac (7599954099180201429539) (4457155457550000000000) := rfl
  have hInt10 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7599954099180201429539 : Int) * 4457155457550000000000 = (7599954099180201429539 : Int) * 4457155457550000000000 := rfl
  have hBridge13 : (q11EdgeS004G020082P04U / q11EdgeS004G020082Y) = q11EdgeS004G020082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G020082P04LogK : Int := 1
def q11EdgeS004G020082P04LogDown : Rat := ((160913458517 : Rat) / 137438953472)
def q11EdgeS004G020082P04LogUp : Rat := ((1287307668137 : Rat) / 1099511627776)
def q11EdgeS004G020082P04LogY : Rat := ((23474505045 : Rat) / 298352411989)
theorem q11EdgeS004G020082P04LogK_exact : logRed q11EdgeS004G020082P04LogArgument = q11EdgeS004G020082P04LogK := by
  have hBridge1 : q11EdgeS004G020082P04LogArgument = N3.frac (77625537082413696839176138015929899181752521) (33150653393527298359355878426495338025000000) := rfl
  have hInt2 : (33150653393527298359355878426495338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10683882990649097185302869182650933872450119 : Int) * 77625537082413696839176138015929899181752521 + (25017369806555016861972268128883716487693943 : Int) * 33150653393527298359355878426495338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G020082P04LogArgument.num = (77625537082413696839176138015929899181752521 : Int) ∧ q11EdgeS004G020082P04LogArgument.den = (33150653393527298359355878426495338025000000 : Nat) := N3.canonical hInt2 (-10683882990649097185302869182650933872450119) (25017369806555016861972268128883716487693943) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 77625537082413696839176138015929899181752521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (77625537082413696839176138015929899181752521 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 77625537082413696839176138015929899181752521 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33150653393527298359355878426495338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33150653393527298359355878426495338025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33150653393527298359355878426495338025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (66301306787054596718711756852990676050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77625537082413696839176138015929899181752521 : Int) * 1 * (66301306787054596718711756852990676050000000 : Int) = (77625537082413696839176138015929899181752521 : Int) * 33150653393527298359355878426495338025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G020082P04LogArgument / pow2z (1 : Int)) = N3.frac (77625537082413696839176138015929899181752521) (66301306787054596718711756852990676050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (66301306787054596718711756852990676050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66301306787054596718711756852990676049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (77625537082413696839176138015929899181752521 : Int) * 3 ≤ (4 : Int) * 66301306787054596718711756852990676050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32328615900977296357318613364173006654742437 rfl
  have hBridge42 : (q11EdgeS004G020082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (66301306787054596718711756852990676050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66301306787054596718711756852990676049999999 rfl
  have hInt45 : (2 : Int) * 66301306787054596718711756852990676050000000 ≤ (77625537082413696839176138015929899181752521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100273997673131897080104900341808345445257563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G020082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G020082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G020082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 77625537082413696839176138015929899181752521 : Int) - (Nat.log2 33150653393527298359355878426495338025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G020082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G020082P04LogDown_exact : rdn (q11EdgeS004G020082P04LogArgument / pow2z q11EdgeS004G020082P04LogK) = q11EdgeS004G020082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G020082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P04LogArgument = N3.frac (77625537082413696839176138015929899181752521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66301306787054596718711756852990676050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77625537082413696839176138015929899181752521 : Int) * 1 * (66301306787054596718711756852990676050000000 : Int) = (77625537082413696839176138015929899181752521 : Int) * 33150653393527298359355878426495338025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P04LogArgument / pow2z q11EdgeS004G020082P04LogK) = N3.frac (77625537082413696839176138015929899181752521) (66301306787054596718711756852990676050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66301306787054596718711756852990676050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1287307668136 : Int) * 66301306787054596718711756852990676050000000 ≤ (77625537082413696839176138015929899181752521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58130460995632764321073523960601498301623296 rfl
  have hInt18 : (77625537082413696839176138015929899181752521 : Int) * 1099511627776 < ((1287307668136 : Int)+1) * 66301306787054596718711756852990676050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8170845791421832397638232892389177748376703 rfl
  have hBridge19 : (rdn (q11EdgeS004G020082P04LogArgument / pow2z q11EdgeS004G020082P04LogK)) = N3.frac (1287307668136) 1099511627776 := root129_rdn_cert (1287307668136 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P04LogDown = N3.frac (160913458517) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287307668136 : Int) * 137438953472 = (160913458517 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G020082P04LogArgument / pow2z q11EdgeS004G020082P04LogK)) = q11EdgeS004G020082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P04LogUp_exact : rup (q11EdgeS004G020082P04LogArgument / pow2z q11EdgeS004G020082P04LogK) = q11EdgeS004G020082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G020082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P04LogArgument = N3.frac (77625537082413696839176138015929899181752521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66301306787054596718711756852990676050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77625537082413696839176138015929899181752521 : Int) * 1 * (66301306787054596718711756852990676050000000 : Int) = (77625537082413696839176138015929899181752521 : Int) * 33150653393527298359355878426495338025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P04LogArgument / pow2z q11EdgeS004G020082P04LogK) = N3.frac (77625537082413696839176138015929899181752521) (66301306787054596718711756852990676050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66301306787054596718711756852990676050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1287307668137 : Int)-1) * 66301306787054596718711756852990676050000000 < (77625537082413696839176138015929899181752521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58130460995632764321073523960601498301623295 rfl
  have hInt18 : (77625537082413696839176138015929899181752521 : Int) * 1099511627776 ≤ (1287307668137 : Int) * 66301306787054596718711756852990676050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8170845791421832397638232892389177748376704 rfl
  have hBridge19 : (rup (q11EdgeS004G020082P04LogArgument / pow2z q11EdgeS004G020082P04LogK)) = N3.frac (1287307668137) 1099511627776 := root129_rup_cert (1287307668137 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P04LogUp = N3.frac (1287307668137) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287307668137 : Int) * 1099511627776 = (1287307668137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G020082P04LogArgument / pow2z q11EdgeS004G020082P04LogK)) = q11EdgeS004G020082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P04LogY_exact : logCoordinate q11EdgeS004G020082P04LogDown = q11EdgeS004G020082P04LogY := by
  have hBridge1 : q11EdgeS004G020082P04LogDown = N3.frac (160913458517) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((160913458517 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (23474505045 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G020082P04LogDown - (1 : Rat)) = N3.frac (23474505045) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((160913458517 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (298352411989 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G020082P04LogDown + (1 : Rat)) = N3.frac (298352411989) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23474505045 : Int) * 137438953472 * (298352411989 : Int) = (23474505045 : Int) * 137438953472 * (298352411989 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G020082P04LogDown - (1 : Rat)) / (q11EdgeS004G020082P04LogDown + (1 : Rat))) = N3.frac (23474505045) (298352411989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G020082P04LogDown = ((q11EdgeS004G020082P04LogDown - (1 : Rat)) / (q11EdgeS004G020082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G020082P04LogDown = N3.frac (23474505045) (298352411989) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G020082P04LogY = N3.frac (23474505045) (298352411989) := rfl
  have hInt23 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23474505045 : Int) * 298352411989 = (23474505045 : Int) * 298352411989 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G020082P04LogDown = q11EdgeS004G020082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G020082P04LogH0 : Rat := ((431206057990404976706373840641220300056100280006745955394725383100460912736341733839619723430911199469980284830568252 : Rat) / 430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277)
def q11EdgeS004G020082P04LogH1 : Rat := ((4852264126628881985741727594905021181017763929671406943262984170926688862374679886237996154317 : Rat) / 14502684707822952512022576623524974696008762674917258045455292334201836324871584751794105605511)
def q11EdgeS004G020082P04LogH2 : Rat := ((54549836851149229357561369785914313876943615420701094983171191136095072 : Rat) / 271542647903599491569792885420491244503549744274549846778883651704330985)
def q11EdgeS004G020082P04LogH3 : Rat := ((87580519048602033938505596751336450078238143751 : Rat) / 610111116246422591881761998755389214486494551357)
def q11EdgeS004G020082P04LogH4 : Rat := ((984115250620163474365556 : Rat) / 8812402012225745102675979)
def q11EdgeS004G020082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P04LogP1 : Rat := ((551052387107730452025 : Rat) / 89014161739653990936121)
def q11EdgeS004G020082P04LogP2 : Rat := ((303658733337128014493536317643510826600625 : Rat) / 7923520990213280414048857126693366421902526641)
def q11EdgeS004G020082P04LogP3 : Rat := ((167331869871534160714981521625326274999106906099541725397515625 : Rat) / 705305578970388289791669832261016219489739595518311290334762731699561)
def q11EdgeS004G020082P04LogP4 : Rat := ((92208626331909020593481047966582120006294995768100570851802368748469656093250390625 : Rat) / 62782184882350443774989509192748808207830141449858259937035897550657300107669198059714742881)
def q11EdgeS004G020082P04LogP5 : Rat := ((50811783652123197060210764590957320526699911326727673763541255124623615058493091920510832008539072265625 : Rat) / 5588503559486402068528271955286754906015203065361977031189369988422229114702263929112150115942603031613970010504601)
def q11EdgeS004G020082P04LogP6 : Rat := ((27999954674704041779140261921226766902516779737105814055112471968022857933863312684048965845597967455926907211924922119140625 : Rat) / 497455959726754632173543814220839972697281485549036784061667615795275696331774580765984235761760535335478038369902795222332263211567592721)
theorem q11EdgeS004G020082P04LogH6_exact : hsum (q11EdgeS004G020082P04LogY ^ 2) 6 0 = q11EdgeS004G020082P04LogH6 := by
  have hBridge1 : q11EdgeS004G020082P04LogY = N3.frac (23474505045) (298352411989) := rfl
  have hInt2 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23474505045 : Int) * (23474505045 : Int) * (89014161739653990936121 : Int) = (551052387107730452025 : Int) * 298352411989 * 298352411989 := rfl
  have hBridge6 : (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) = N3.frac (551052387107730452025) (89014161739653990936121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P04LogY ^ 2) = (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) := pow_two q11EdgeS004G020082P04LogY
  have hBridge8 : (q11EdgeS004G020082P04LogY ^ 2) = N3.frac (551052387107730452025) (89014161739653990936121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G020082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G020082P04LogH5_exact : hsum (q11EdgeS004G020082P04LogY ^ 2) 5 1 = q11EdgeS004G020082P04LogH5 := by
  have hBridge1 : q11EdgeS004G020082P04LogY = N3.frac (23474505045) (298352411989) := rfl
  have hInt2 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23474505045 : Int) * (23474505045 : Int) * (89014161739653990936121 : Int) = (551052387107730452025 : Int) * 298352411989 * 298352411989 := rfl
  have hBridge6 : (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) = N3.frac (551052387107730452025) (89014161739653990936121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P04LogY ^ 2) = (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) := pow_two q11EdgeS004G020082P04LogY
  have hBridge8 : (q11EdgeS004G020082P04LogY ^ 2) = N3.frac (551052387107730452025) (89014161739653990936121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (551052387107730452025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 89014161739653990936121 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH6)) = q11EdgeS004G020082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P04LogY ^ 2) 5 0 q11EdgeS004G020082P04LogH6 q11EdgeS004G020082P04LogH5 q11EdgeS004G020082P04LogH6_exact hBridge32
theorem q11EdgeS004G020082P04LogH4_exact : hsum (q11EdgeS004G020082P04LogY ^ 2) 4 2 = q11EdgeS004G020082P04LogH4 := by
  have hBridge1 : q11EdgeS004G020082P04LogY = N3.frac (23474505045) (298352411989) := rfl
  have hInt2 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23474505045 : Int) * (23474505045 : Int) * (89014161739653990936121 : Int) = (551052387107730452025 : Int) * 298352411989 * 298352411989 := rfl
  have hBridge6 : (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) = N3.frac (551052387107730452025) (89014161739653990936121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P04LogY ^ 2) = (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) := pow_two q11EdgeS004G020082P04LogY
  have hBridge8 : (q11EdgeS004G020082P04LogY ^ 2) = N3.frac (551052387107730452025) (89014161739653990936121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P04LogH4 = N3.frac (984115250620163474365556) (8812402012225745102675979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (979155779136193900297331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (551052387107730452025 : Int) * (1 : Int) * (979155779136193900297331 : Int) = (551052387107730452025 : Int) * 89014161739653990936121 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH5) = N3.frac (551052387107730452025) (979155779136193900297331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (979155779136193900297331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8812402012225745102675979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 979155779136193900297331 + (551052387107730452025 : Int) * 9) * (8812402012225745102675979 : Int) = (984115250620163474365556 : Int) * 9 * 979155779136193900297331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH5)) = N3.frac (984115250620163474365556) (8812402012225745102675979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8812402012225745102675979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8812402012225745102675979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (984115250620163474365556 : Int) * 8812402012225745102675979 = (984115250620163474365556 : Int) * 8812402012225745102675979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH5)) = q11EdgeS004G020082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P04LogY ^ 2) 4 1 q11EdgeS004G020082P04LogH5 q11EdgeS004G020082P04LogH4 q11EdgeS004G020082P04LogH5_exact hBridge32
theorem q11EdgeS004G020082P04LogH3_exact : hsum (q11EdgeS004G020082P04LogY ^ 2) 3 3 = q11EdgeS004G020082P04LogH3 := by
  have hBridge1 : q11EdgeS004G020082P04LogY = N3.frac (23474505045) (298352411989) := rfl
  have hInt2 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23474505045 : Int) * (23474505045 : Int) * (89014161739653990936121 : Int) = (551052387107730452025 : Int) * 298352411989 * 298352411989 := rfl
  have hBridge6 : (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) = N3.frac (551052387107730452025) (89014161739653990936121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P04LogY ^ 2) = (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) := pow_two q11EdgeS004G020082P04LogY
  have hBridge8 : (q11EdgeS004G020082P04LogY ^ 2) = N3.frac (551052387107730452025) (89014161739653990936121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P04LogH3 = N3.frac (87580519048602033938505596751336450078238143751) (610111116246422591881761998755389214486494551357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P04LogH4 = N3.frac (984115250620163474365556) (8812402012225745102675979) := rfl
  have hInt19 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8812402012225745102675979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87158730892346084554537428393627030640927793051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (551052387107730452025 : Int) * (984115250620163474365556 : Int) * (87158730892346084554537428393627030640927793051 : Int) = (60255450893707054852595479672774205330050100 : Int) * 89014161739653990936121 * 8812402012225745102675979 := rfl
  have hBridge23 : ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH4) = N3.frac (60255450893707054852595479672774205330050100) (87158730892346084554537428393627030640927793051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87158730892346084554537428393627030640927793051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (610111116246422591881761998755389214486494551357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 87158730892346084554537428393627030640927793051 + (60255450893707054852595479672774205330050100 : Int) * 7) * (610111116246422591881761998755389214486494551357 : Int) = (87580519048602033938505596751336450078238143751 : Int) * 7 * 87158730892346084554537428393627030640927793051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH4)) = N3.frac (87580519048602033938505596751336450078238143751) (610111116246422591881761998755389214486494551357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (610111116246422591881761998755389214486494551357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (610111116246422591881761998755389214486494551357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87580519048602033938505596751336450078238143751 : Int) * 610111116246422591881761998755389214486494551357 = (87580519048602033938505596751336450078238143751 : Int) * 610111116246422591881761998755389214486494551357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH4)) = q11EdgeS004G020082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P04LogY ^ 2) 3 2 q11EdgeS004G020082P04LogH4 q11EdgeS004G020082P04LogH3 q11EdgeS004G020082P04LogH4_exact hBridge32
theorem q11EdgeS004G020082P04LogH2_exact : hsum (q11EdgeS004G020082P04LogY ^ 2) 2 4 = q11EdgeS004G020082P04LogH2 := by
  have hBridge1 : q11EdgeS004G020082P04LogY = N3.frac (23474505045) (298352411989) := rfl
  have hInt2 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23474505045 : Int) * (23474505045 : Int) * (89014161739653990936121 : Int) = (551052387107730452025 : Int) * 298352411989 * 298352411989 := rfl
  have hBridge6 : (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) = N3.frac (551052387107730452025) (89014161739653990936121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P04LogY ^ 2) = (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) := pow_two q11EdgeS004G020082P04LogY
  have hBridge8 : (q11EdgeS004G020082P04LogY ^ 2) = N3.frac (551052387107730452025) (89014161739653990936121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P04LogH2 = N3.frac (54549836851149229357561369785914313876943615420701094983171191136095072) (271542647903599491569792885420491244503549744274549846778883651704330985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P04LogH3 = N3.frac (87580519048602033938505596751336450078238143751) (610111116246422591881761998755389214486494551357) := rfl
  have hInt19 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (610111116246422591881761998755389214486494551357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54308529580719898313958577084098248900709948854909969355776730340866197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (551052387107730452025 : Int) * (87580519048602033938505596751336450078238143751 : Int) * (54308529580719898313958577084098248900709948854909969355776730340866197 : Int) = (48261454085866208720558540363212995246733313158225125478892159045775 : Int) * 89014161739653990936121 * 610111116246422591881761998755389214486494551357 := rfl
  have hBridge23 : ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH3) = N3.frac (48261454085866208720558540363212995246733313158225125478892159045775) (54308529580719898313958577084098248900709948854909969355776730340866197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54308529580719898313958577084098248900709948854909969355776730340866197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (271542647903599491569792885420491244503549744274549846778883651704330985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54308529580719898313958577084098248900709948854909969355776730340866197 + (48261454085866208720558540363212995246733313158225125478892159045775 : Int) * 5) * (271542647903599491569792885420491244503549744274549846778883651704330985 : Int) = (54549836851149229357561369785914313876943615420701094983171191136095072 : Int) * 5 * 54308529580719898313958577084098248900709948854909969355776730340866197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH3)) = N3.frac (54549836851149229357561369785914313876943615420701094983171191136095072) (271542647903599491569792885420491244503549744274549846778883651704330985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (271542647903599491569792885420491244503549744274549846778883651704330985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (271542647903599491569792885420491244503549744274549846778883651704330985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54549836851149229357561369785914313876943615420701094983171191136095072 : Int) * 271542647903599491569792885420491244503549744274549846778883651704330985 = (54549836851149229357561369785914313876943615420701094983171191136095072 : Int) * 271542647903599491569792885420491244503549744274549846778883651704330985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH3)) = q11EdgeS004G020082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P04LogY ^ 2) 2 3 q11EdgeS004G020082P04LogH3 q11EdgeS004G020082P04LogH2 q11EdgeS004G020082P04LogH3_exact hBridge32
theorem q11EdgeS004G020082P04LogH1_exact : hsum (q11EdgeS004G020082P04LogY ^ 2) 1 5 = q11EdgeS004G020082P04LogH1 := by
  have hBridge1 : q11EdgeS004G020082P04LogY = N3.frac (23474505045) (298352411989) := rfl
  have hInt2 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23474505045 : Int) * (23474505045 : Int) * (89014161739653990936121 : Int) = (551052387107730452025 : Int) * 298352411989 * 298352411989 := rfl
  have hBridge6 : (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) = N3.frac (551052387107730452025) (89014161739653990936121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P04LogY ^ 2) = (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) := pow_two q11EdgeS004G020082P04LogY
  have hBridge8 : (q11EdgeS004G020082P04LogY ^ 2) = N3.frac (551052387107730452025) (89014161739653990936121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P04LogH1 = N3.frac (4852264126628881985741727594905021181017763929671406943262984170926688862374679886237996154317) (14502684707822952512022576623524974696008762674917258045455292334201836324871584751794105605511) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P04LogH2 = N3.frac (54549836851149229357561369785914313876943615420701094983171191136095072) (271542647903599491569792885420491244503549744274549846778883651704330985) := rfl
  have hInt19 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (271542647903599491569792885420491244503549744274549846778883651704330985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4834228235940984170674192207841658232002920891639086015151764111400612108290528250598035201837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (551052387107730452025 : Int) * (54549836851149229357561369785914313876943615420701094983171191136095072 : Int) * (4834228235940984170674192207841658232002920891639086015151764111400612108290528250598035201837 : Int) = (6011963562632605022511795687787649671614346010773642703740019842025584694717211879986984160 : Int) * 89014161739653990936121 * 271542647903599491569792885420491244503549744274549846778883651704330985 := rfl
  have hBridge23 : ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH2) = N3.frac (6011963562632605022511795687787649671614346010773642703740019842025584694717211879986984160) (4834228235940984170674192207841658232002920891639086015151764111400612108290528250598035201837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4834228235940984170674192207841658232002920891639086015151764111400612108290528250598035201837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14502684707822952512022576623524974696008762674917258045455292334201836324871584751794105605511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4834228235940984170674192207841658232002920891639086015151764111400612108290528250598035201837 + (6011963562632605022511795687787649671614346010773642703740019842025584694717211879986984160 : Int) * 3) * (14502684707822952512022576623524974696008762674917258045455292334201836324871584751794105605511 : Int) = (4852264126628881985741727594905021181017763929671406943262984170926688862374679886237996154317 : Int) * 3 * 4834228235940984170674192207841658232002920891639086015151764111400612108290528250598035201837 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH2)) = N3.frac (4852264126628881985741727594905021181017763929671406943262984170926688862374679886237996154317) (14502684707822952512022576623524974696008762674917258045455292334201836324871584751794105605511) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14502684707822952512022576623524974696008762674917258045455292334201836324871584751794105605511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14502684707822952512022576623524974696008762674917258045455292334201836324871584751794105605511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4852264126628881985741727594905021181017763929671406943262984170926688862374679886237996154317 : Int) * 14502684707822952512022576623524974696008762674917258045455292334201836324871584751794105605511 = (4852264126628881985741727594905021181017763929671406943262984170926688862374679886237996154317 : Int) * 14502684707822952512022576623524974696008762674917258045455292334201836324871584751794105605511 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH2)) = q11EdgeS004G020082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P04LogY ^ 2) 1 4 q11EdgeS004G020082P04LogH2 q11EdgeS004G020082P04LogH1 q11EdgeS004G020082P04LogH2_exact hBridge32
theorem q11EdgeS004G020082P04LogH0_exact : hsum (q11EdgeS004G020082P04LogY ^ 2) 0 6 = q11EdgeS004G020082P04LogH0 := by
  have hBridge1 : q11EdgeS004G020082P04LogY = N3.frac (23474505045) (298352411989) := rfl
  have hInt2 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23474505045 : Int) * (23474505045 : Int) * (89014161739653990936121 : Int) = (551052387107730452025 : Int) * 298352411989 * 298352411989 := rfl
  have hBridge6 : (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) = N3.frac (551052387107730452025) (89014161739653990936121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P04LogY ^ 2) = (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) := pow_two q11EdgeS004G020082P04LogY
  have hBridge8 : (q11EdgeS004G020082P04LogY ^ 2) = N3.frac (551052387107730452025) (89014161739653990936121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P04LogH0 = N3.frac (431206057990404976706373840641220300056100280006745955394725383100460912736341733839619723430911199469980284830568252) (430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P04LogH1 = N3.frac (4852264126628881985741727594905021181017763929671406943262984170926688862374679886237996154317) (14502684707822952512022576623524974696008762674917258045455292334201836324871584751794105605511) := rfl
  have hInt19 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14502684707822952512022576623524974696008762674917258045455292334201836324871584751794105605511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (551052387107730452025 : Int) * (4852264126628881985741727594905021181017763929671406943262984170926688862374679886237996154317 : Int) * (430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277 : Int) = (891283909952017429696900084140172292929643973873723993143893991949270904267411297984164503330766035704594021713975 : Int) * 89014161739653990936121 * 14502684707822952512022576623524974696008762674917258045455292334201836324871584751794105605511 := rfl
  have hBridge23 : ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH1) = N3.frac (891283909952017429696900084140172292929643973873723993143893991949270904267411297984164503330766035704594021713975) (430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277 + (891283909952017429696900084140172292929643973873723993143893991949270904267411297984164503330766035704594021713975 : Int) * 1) * (430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277 : Int) = (431206057990404976706373840641220300056100280006745955394725383100460912736341733839619723430911199469980284830568252 : Int) * 1 * 430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH1)) = N3.frac (431206057990404976706373840641220300056100280006745955394725383100460912736341733839619723430911199469980284830568252) (430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (431206057990404976706373840641220300056100280006745955394725383100460912736341733839619723430911199469980284830568252 : Int) * 430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277 = (431206057990404976706373840641220300056100280006745955394725383100460912736341733839619723430911199469980284830568252 : Int) * 430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P04LogY ^ 2) * q11EdgeS004G020082P04LogH1)) = q11EdgeS004G020082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P04LogY ^ 2) 0 5 q11EdgeS004G020082P04LogH1 q11EdgeS004G020082P04LogH0 q11EdgeS004G020082P04LogH1_exact hBridge32
theorem q11EdgeS004G020082P04LogP0_exact : (q11EdgeS004G020082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P04LogP0 := by
  have hBridge1 : q11EdgeS004G020082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G020082P04LogP1_exact : (q11EdgeS004G020082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P04LogP1 := by
  have hBridge1 : q11EdgeS004G020082P04LogP1 = N3.frac (551052387107730452025) (89014161739653990936121) := rfl
  have hBridge2 : q11EdgeS004G020082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P04LogY = N3.frac (23474505045) (298352411989) := rfl
  have hInt4 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23474505045 : Int) * (23474505045 : Int) * (89014161739653990936121 : Int) = (551052387107730452025 : Int) * 298352411989 * 298352411989 := rfl
  have hBridge8 : (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) = N3.frac (551052387107730452025) (89014161739653990936121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P04LogY ^ 2) = (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) := pow_two q11EdgeS004G020082P04LogY
  have hBridge10 : (q11EdgeS004G020082P04LogY ^ 2) = N3.frac (551052387107730452025) (89014161739653990936121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (551052387107730452025 : Int) * (89014161739653990936121 : Int) = (551052387107730452025 : Int) * 1 * 89014161739653990936121 := rfl
  have hBridge15 : (q11EdgeS004G020082P04LogP0 * (q11EdgeS004G020082P04LogY ^ 2)) = N3.frac (551052387107730452025) (89014161739653990936121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (551052387107730452025 : Int) * 89014161739653990936121 = (551052387107730452025 : Int) * 89014161739653990936121 := rfl
  have hBridge19 : (q11EdgeS004G020082P04LogP0 * (q11EdgeS004G020082P04LogY ^ 2)) = q11EdgeS004G020082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P04LogY ^ 2) 0 q11EdgeS004G020082P04LogP0 q11EdgeS004G020082P04LogP1 q11EdgeS004G020082P04LogP0_exact hBridge19
theorem q11EdgeS004G020082P04LogP2_exact : (q11EdgeS004G020082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P04LogP2 := by
  have hBridge1 : q11EdgeS004G020082P04LogP2 = N3.frac (303658733337128014493536317643510826600625) (7923520990213280414048857126693366421902526641) := rfl
  have hBridge2 : q11EdgeS004G020082P04LogP1 = N3.frac (551052387107730452025) (89014161739653990936121) := rfl
  have hBridge3 : q11EdgeS004G020082P04LogY = N3.frac (23474505045) (298352411989) := rfl
  have hInt4 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23474505045 : Int) * (23474505045 : Int) * (89014161739653990936121 : Int) = (551052387107730452025 : Int) * 298352411989 * 298352411989 := rfl
  have hBridge8 : (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) = N3.frac (551052387107730452025) (89014161739653990936121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P04LogY ^ 2) = (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) := pow_two q11EdgeS004G020082P04LogY
  have hBridge10 : (q11EdgeS004G020082P04LogY ^ 2) = N3.frac (551052387107730452025) (89014161739653990936121) := hBridge9.trans hBridge8
  have hInt11 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7923520990213280414048857126693366421902526641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (551052387107730452025 : Int) * (551052387107730452025 : Int) * (7923520990213280414048857126693366421902526641 : Int) = (303658733337128014493536317643510826600625 : Int) * 89014161739653990936121 * 89014161739653990936121 := rfl
  have hBridge15 : (q11EdgeS004G020082P04LogP1 * (q11EdgeS004G020082P04LogY ^ 2)) = N3.frac (303658733337128014493536317643510826600625) (7923520990213280414048857126693366421902526641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7923520990213280414048857126693366421902526641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7923520990213280414048857126693366421902526641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (303658733337128014493536317643510826600625 : Int) * 7923520990213280414048857126693366421902526641 = (303658733337128014493536317643510826600625 : Int) * 7923520990213280414048857126693366421902526641 := rfl
  have hBridge19 : (q11EdgeS004G020082P04LogP1 * (q11EdgeS004G020082P04LogY ^ 2)) = q11EdgeS004G020082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P04LogY ^ 2) 1 q11EdgeS004G020082P04LogP1 q11EdgeS004G020082P04LogP2 q11EdgeS004G020082P04LogP1_exact hBridge19
theorem q11EdgeS004G020082P04LogP3_exact : (q11EdgeS004G020082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P04LogP3 := by
  have hBridge1 : q11EdgeS004G020082P04LogP3 = N3.frac (167331869871534160714981521625326274999106906099541725397515625) (705305578970388289791669832261016219489739595518311290334762731699561) := rfl
  have hBridge2 : q11EdgeS004G020082P04LogP2 = N3.frac (303658733337128014493536317643510826600625) (7923520990213280414048857126693366421902526641) := rfl
  have hBridge3 : q11EdgeS004G020082P04LogY = N3.frac (23474505045) (298352411989) := rfl
  have hInt4 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23474505045 : Int) * (23474505045 : Int) * (89014161739653990936121 : Int) = (551052387107730452025 : Int) * 298352411989 * 298352411989 := rfl
  have hBridge8 : (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) = N3.frac (551052387107730452025) (89014161739653990936121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P04LogY ^ 2) = (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) := pow_two q11EdgeS004G020082P04LogY
  have hBridge10 : (q11EdgeS004G020082P04LogY ^ 2) = N3.frac (551052387107730452025) (89014161739653990936121) := hBridge9.trans hBridge8
  have hInt11 : (7923520990213280414048857126693366421902526641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (705305578970388289791669832261016219489739595518311290334762731699561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (303658733337128014493536317643510826600625 : Int) * (551052387107730452025 : Int) * (705305578970388289791669832261016219489739595518311290334762731699561 : Int) = (167331869871534160714981521625326274999106906099541725397515625 : Int) * 7923520990213280414048857126693366421902526641 * 89014161739653990936121 := rfl
  have hBridge15 : (q11EdgeS004G020082P04LogP2 * (q11EdgeS004G020082P04LogY ^ 2)) = N3.frac (167331869871534160714981521625326274999106906099541725397515625) (705305578970388289791669832261016219489739595518311290334762731699561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (705305578970388289791669832261016219489739595518311290334762731699561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (705305578970388289791669832261016219489739595518311290334762731699561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167331869871534160714981521625326274999106906099541725397515625 : Int) * 705305578970388289791669832261016219489739595518311290334762731699561 = (167331869871534160714981521625326274999106906099541725397515625 : Int) * 705305578970388289791669832261016219489739595518311290334762731699561 := rfl
  have hBridge19 : (q11EdgeS004G020082P04LogP2 * (q11EdgeS004G020082P04LogY ^ 2)) = q11EdgeS004G020082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P04LogY ^ 2) 2 q11EdgeS004G020082P04LogP2 q11EdgeS004G020082P04LogP3 q11EdgeS004G020082P04LogP2_exact hBridge19
theorem q11EdgeS004G020082P04LogP4_exact : (q11EdgeS004G020082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P04LogP4 := by
  have hBridge1 : q11EdgeS004G020082P04LogP4 = N3.frac (92208626331909020593481047966582120006294995768100570851802368748469656093250390625) (62782184882350443774989509192748808207830141449858259937035897550657300107669198059714742881) := rfl
  have hBridge2 : q11EdgeS004G020082P04LogP3 = N3.frac (167331869871534160714981521625326274999106906099541725397515625) (705305578970388289791669832261016219489739595518311290334762731699561) := rfl
  have hBridge3 : q11EdgeS004G020082P04LogY = N3.frac (23474505045) (298352411989) := rfl
  have hInt4 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23474505045 : Int) * (23474505045 : Int) * (89014161739653990936121 : Int) = (551052387107730452025 : Int) * 298352411989 * 298352411989 := rfl
  have hBridge8 : (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) = N3.frac (551052387107730452025) (89014161739653990936121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P04LogY ^ 2) = (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) := pow_two q11EdgeS004G020082P04LogY
  have hBridge10 : (q11EdgeS004G020082P04LogY ^ 2) = N3.frac (551052387107730452025) (89014161739653990936121) := hBridge9.trans hBridge8
  have hInt11 : (705305578970388289791669832261016219489739595518311290334762731699561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62782184882350443774989509192748808207830141449858259937035897550657300107669198059714742881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167331869871534160714981521625326274999106906099541725397515625 : Int) * (551052387107730452025 : Int) * (62782184882350443774989509192748808207830141449858259937035897550657300107669198059714742881 : Int) = (92208626331909020593481047966582120006294995768100570851802368748469656093250390625 : Int) * 705305578970388289791669832261016219489739595518311290334762731699561 * 89014161739653990936121 := rfl
  have hBridge15 : (q11EdgeS004G020082P04LogP3 * (q11EdgeS004G020082P04LogY ^ 2)) = N3.frac (92208626331909020593481047966582120006294995768100570851802368748469656093250390625) (62782184882350443774989509192748808207830141449858259937035897550657300107669198059714742881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62782184882350443774989509192748808207830141449858259937035897550657300107669198059714742881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62782184882350443774989509192748808207830141449858259937035897550657300107669198059714742881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92208626331909020593481047966582120006294995768100570851802368748469656093250390625 : Int) * 62782184882350443774989509192748808207830141449858259937035897550657300107669198059714742881 = (92208626331909020593481047966582120006294995768100570851802368748469656093250390625 : Int) * 62782184882350443774989509192748808207830141449858259937035897550657300107669198059714742881 := rfl
  have hBridge19 : (q11EdgeS004G020082P04LogP3 * (q11EdgeS004G020082P04LogY ^ 2)) = q11EdgeS004G020082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P04LogY ^ 2) 3 q11EdgeS004G020082P04LogP3 q11EdgeS004G020082P04LogP4 q11EdgeS004G020082P04LogP3_exact hBridge19
theorem q11EdgeS004G020082P04LogP5_exact : (q11EdgeS004G020082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P04LogP5 := by
  have hBridge1 : q11EdgeS004G020082P04LogP5 = N3.frac (50811783652123197060210764590957320526699911326727673763541255124623615058493091920510832008539072265625) (5588503559486402068528271955286754906015203065361977031189369988422229114702263929112150115942603031613970010504601) := rfl
  have hBridge2 : q11EdgeS004G020082P04LogP4 = N3.frac (92208626331909020593481047966582120006294995768100570851802368748469656093250390625) (62782184882350443774989509192748808207830141449858259937035897550657300107669198059714742881) := rfl
  have hBridge3 : q11EdgeS004G020082P04LogY = N3.frac (23474505045) (298352411989) := rfl
  have hInt4 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23474505045 : Int) * (23474505045 : Int) * (89014161739653990936121 : Int) = (551052387107730452025 : Int) * 298352411989 * 298352411989 := rfl
  have hBridge8 : (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) = N3.frac (551052387107730452025) (89014161739653990936121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P04LogY ^ 2) = (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) := pow_two q11EdgeS004G020082P04LogY
  have hBridge10 : (q11EdgeS004G020082P04LogY ^ 2) = N3.frac (551052387107730452025) (89014161739653990936121) := hBridge9.trans hBridge8
  have hInt11 : (62782184882350443774989509192748808207830141449858259937035897550657300107669198059714742881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5588503559486402068528271955286754906015203065361977031189369988422229114702263929112150115942603031613970010504601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92208626331909020593481047966582120006294995768100570851802368748469656093250390625 : Int) * (551052387107730452025 : Int) * (5588503559486402068528271955286754906015203065361977031189369988422229114702263929112150115942603031613970010504601 : Int) = (50811783652123197060210764590957320526699911326727673763541255124623615058493091920510832008539072265625 : Int) * 62782184882350443774989509192748808207830141449858259937035897550657300107669198059714742881 * 89014161739653990936121 := rfl
  have hBridge15 : (q11EdgeS004G020082P04LogP4 * (q11EdgeS004G020082P04LogY ^ 2)) = N3.frac (50811783652123197060210764590957320526699911326727673763541255124623615058493091920510832008539072265625) (5588503559486402068528271955286754906015203065361977031189369988422229114702263929112150115942603031613970010504601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5588503559486402068528271955286754906015203065361977031189369988422229114702263929112150115942603031613970010504601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5588503559486402068528271955286754906015203065361977031189369988422229114702263929112150115942603031613970010504601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50811783652123197060210764590957320526699911326727673763541255124623615058493091920510832008539072265625 : Int) * 5588503559486402068528271955286754906015203065361977031189369988422229114702263929112150115942603031613970010504601 = (50811783652123197060210764590957320526699911326727673763541255124623615058493091920510832008539072265625 : Int) * 5588503559486402068528271955286754906015203065361977031189369988422229114702263929112150115942603031613970010504601 := rfl
  have hBridge19 : (q11EdgeS004G020082P04LogP4 * (q11EdgeS004G020082P04LogY ^ 2)) = q11EdgeS004G020082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P04LogY ^ 2) 4 q11EdgeS004G020082P04LogP4 q11EdgeS004G020082P04LogP5 q11EdgeS004G020082P04LogP4_exact hBridge19
theorem q11EdgeS004G020082P04LogP6_exact : (q11EdgeS004G020082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P04LogP6 := by
  have hBridge1 : q11EdgeS004G020082P04LogP6 = N3.frac (27999954674704041779140261921226766902516779737105814055112471968022857933863312684048965845597967455926907211924922119140625) (497455959726754632173543814220839972697281485549036784061667615795275696331774580765984235761760535335478038369902795222332263211567592721) := rfl
  have hBridge2 : q11EdgeS004G020082P04LogP5 = N3.frac (50811783652123197060210764590957320526699911326727673763541255124623615058493091920510832008539072265625) (5588503559486402068528271955286754906015203065361977031189369988422229114702263929112150115942603031613970010504601) := rfl
  have hBridge3 : q11EdgeS004G020082P04LogY = N3.frac (23474505045) (298352411989) := rfl
  have hInt4 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23474505045 : Int) * (23474505045 : Int) * (89014161739653990936121 : Int) = (551052387107730452025 : Int) * 298352411989 * 298352411989 := rfl
  have hBridge8 : (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) = N3.frac (551052387107730452025) (89014161739653990936121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P04LogY ^ 2) = (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) := pow_two q11EdgeS004G020082P04LogY
  have hBridge10 : (q11EdgeS004G020082P04LogY ^ 2) = N3.frac (551052387107730452025) (89014161739653990936121) := hBridge9.trans hBridge8
  have hInt11 : (5588503559486402068528271955286754906015203065361977031189369988422229114702263929112150115942603031613970010504601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (497455959726754632173543814220839972697281485549036784061667615795275696331774580765984235761760535335478038369902795222332263211567592721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50811783652123197060210764590957320526699911326727673763541255124623615058493091920510832008539072265625 : Int) * (551052387107730452025 : Int) * (497455959726754632173543814220839972697281485549036784061667615795275696331774580765984235761760535335478038369902795222332263211567592721 : Int) = (27999954674704041779140261921226766902516779737105814055112471968022857933863312684048965845597967455926907211924922119140625 : Int) * 5588503559486402068528271955286754906015203065361977031189369988422229114702263929112150115942603031613970010504601 * 89014161739653990936121 := rfl
  have hBridge15 : (q11EdgeS004G020082P04LogP5 * (q11EdgeS004G020082P04LogY ^ 2)) = N3.frac (27999954674704041779140261921226766902516779737105814055112471968022857933863312684048965845597967455926907211924922119140625) (497455959726754632173543814220839972697281485549036784061667615795275696331774580765984235761760535335478038369902795222332263211567592721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (497455959726754632173543814220839972697281485549036784061667615795275696331774580765984235761760535335478038369902795222332263211567592721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (497455959726754632173543814220839972697281485549036784061667615795275696331774580765984235761760535335478038369902795222332263211567592721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27999954674704041779140261921226766902516779737105814055112471968022857933863312684048965845597967455926907211924922119140625 : Int) * 497455959726754632173543814220839972697281485549036784061667615795275696331774580765984235761760535335478038369902795222332263211567592721 = (27999954674704041779140261921226766902516779737105814055112471968022857933863312684048965845597967455926907211924922119140625 : Int) * 497455959726754632173543814220839972697281485549036784061667615795275696331774580765984235761760535335478038369902795222332263211567592721 := rfl
  have hBridge19 : (q11EdgeS004G020082P04LogP5 * (q11EdgeS004G020082P04LogY ^ 2)) = q11EdgeS004G020082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P04LogY ^ 2) 5 q11EdgeS004G020082P04LogP5 q11EdgeS004G020082P04LogP6 q11EdgeS004G020082P04LogP5_exact hBridge19
def q11EdgeS004G020082P04LogPositive : QI := ⟨((467750956029 : Rat) / 549755813888), ((233875478015 : Rat) / 274877906944)⟩
theorem q11EdgeS004G020082P04LogPositive_exact : logPos q11EdgeS004G020082P04LogArgument q11EdgeS004G020082P04LogK = q11EdgeS004G020082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G020082P04LogArgument q11EdgeS004G020082P04LogK q11EdgeS004G020082P04LogDown q11EdgeS004G020082P04LogUp q11EdgeS004G020082P04LogY q11EdgeS004G020082P04LogH0 q11EdgeS004G020082P04LogP6 q11EdgeS004G020082P04LogPositive
    q11EdgeS004G020082P04LogDown_exact q11EdgeS004G020082P04LogUp_exact q11EdgeS004G020082P04LogY_exact q11EdgeS004G020082P04LogH0_exact q11EdgeS004G020082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P04LogDown = N3.frac (160913458517) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G020082P04LogUp = N3.frac (1287307668137) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G020082P04LogY = N3.frac (23474505045) (298352411989) := rfl
  have hBridge7 : q11EdgeS004G020082P04LogH0 = N3.frac (431206057990404976706373840641220300056100280006745955394725383100460912736341733839619723430911199469980284830568252) (430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277) := rfl
  have hBridge8 : q11EdgeS004G020082P04LogP6 = N3.frac (27999954674704041779140261921226766902516779737105814055112471968022857933863312684048965845597967455926907211924922119140625) (497455959726754632173543814220839972697281485549036784061667615795275696331774580765984235761760535335478038369902795222332263211567592721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (160913458517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160913458516 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G020082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (298352411989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298352411988 rfl
  have hInt15 : (0 : Int) * 298352411989 ≤ (23474505045 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23474505045 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G020082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (128385450761404759937849358007942033449282242622586664530122383344658781690485845033410121883053764490918211058010871900568726953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23474505045 : Int) * (431206057990404976706373840641220300056100280006745955394725383100460912736341733839619723430911199469980284830568252 : Int) * (128385450761404759937849358007942033449282242622586664530122383344658781690485845033410121883053764490918211058010871900568726953 : Int) = (10122348783730324187286880205788351968623339806044270563946825971981327437854558785862200418560429660905053522305711401790831340 : Int) * 298352411989 * 430314774080452959276676940557080127763170636032872231401581489108511641832074322541635558927580433434275690808854277 := rfl
  have hBridge21 : (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogH0) = N3.frac (10122348783730324187286880205788351968623339806044270563946825971981327437854558785862200418560429660905053522305711401790831340) (128385450761404759937849358007942033449282242622586664530122383344658781690485845033410121883053764490918211058010871900568726953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (128385450761404759937849358007942033449282242622586664530122383344658781690485845033410121883053764490918211058010871900568726953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (128385450761404759937849358007942033449282242622586664530122383344658781690485845033410121883053764490918211058010871900568726953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10122348783730324187286880205788351968623339806044270563946825971981327437854558785862200418560429660905053522305711401790831340 : Int) * (128385450761404759937849358007942033449282242622586664530122383344658781690485845033410121883053764490918211058010871900568726953 : Int) = (20244697567460648374573760411576703937246679612088541127893651943962654875709117571724400837120859321810107044611422803581662680 : Int) * 1 * 128385450761404759937849358007942033449282242622586664530122383344658781690485845033410121883053764490918211058010871900568726953 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogH0)) = N3.frac (20244697567460648374573760411576703937246679612088541127893651943962654875709117571724400837120859321810107044611422803581662680) (128385450761404759937849358007942033449282242622586664530122383344658781690485845033410121883053764490918211058010871900568726953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (497455959726754632173543814220839972697281485549036784061667615795275696331774580765984235761760535335478038369902795222332263211567592721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (148417185442780089884155298606558524563818837356828172460482285290131458431816465752170683905072086490371736031998788738055976247144402694016749532069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23474505045 : Int) * (27999954674704041779140261921226766902516779737105814055112471968022857933863312684048965845597967455926907211924922119140625 : Int) * (148417185442780089884155298606558524563818837356828172460482285290131458431816465752170683905072086490371736031998788738055976247144402694016749532069 : Int) = (657285077271111362626318854232459132242169169135844205735569631255773657243792609942119939769522178085901998497578468446998692626953125 : Int) * 298352411989 * 497455959726754632173543814220839972697281485549036784061667615795275696331774580765984235761760535335478038369902795222332263211567592721 := rfl
  have hBridge31 : (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogP6) = N3.frac (657285077271111362626318854232459132242169169135844205735569631255773657243792609942119939769522178085901998497578468446998692626953125) (148417185442780089884155298606558524563818837356828172460482285290131458431816465752170683905072086490371736031998788738055976247144402694016749532069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (298352411989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (23474505045 : Int) * (23474505045 : Int) * (89014161739653990936121 : Int) = (551052387107730452025 : Int) * 298352411989 * 298352411989 := rfl
  have hBridge36 : (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) = N3.frac (551052387107730452025) (89014161739653990936121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G020082P04LogY ^ 2) = (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogY) := pow_two q11EdgeS004G020082P04LogY
  have hBridge38 : (q11EdgeS004G020082P04LogY ^ 2) = N3.frac (551052387107730452025) (89014161739653990936121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 89014161739653990936121 - (551052387107730452025 : Int) * 1) * (89014161739653990936121 : Int) = (88463109352546260484096 : Int) * 1 * 89014161739653990936121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G020082P04LogY ^ 2)) = N3.frac (88463109352546260484096) (89014161739653990936121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (148417185442780089884155298606558524563818837356828172460482285290131458431816465752170683905072086490371736031998788738055976247144402694016749532069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (89014161739653990936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (147498391817949257636351748274236639567268026031667414440829958594173401497565237933777507591553500965310332833800461474194372502050707543104730169344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (88463109352546260484096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (657285077271111362626318854232459132242169169135844205735569631255773657243792609942119939769522178085901998497578468446998692626953125 : Int) * 89014161739653990936121 * (147498391817949257636351748274236639567268026031667414440829958594173401497565237933777507591553500965310332833800461474194372502050707543104730169344 : Int) = (657285077271111362626318854232459132242169169135844205735569631255773657243792609942119939769522178085901998497578468446998692626953125 : Int) * 148417185442780089884155298606558524563818837356828172460482285290131458431816465752170683905072086490371736031998788738055976247144402694016749532069 * (88463109352546260484096 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogP6) / ((1 : Rat) - (q11EdgeS004G020082P04LogY ^ 2))) = N3.frac (657285077271111362626318854232459132242169169135844205735569631255773657243792609942119939769522178085901998497578468446998692626953125) (147498391817949257636351748274236639567268026031667414440829958594173401497565237933777507591553500965310332833800461474194372502050707543104730169344) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (147498391817949257636351748274236639567268026031667414440829958594173401497565237933777507591553500965310332833800461474194372502050707543104730169344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (73749195908974628818175874137118319783634013015833707220414979297086700748782618966888753795776750482655166416900230737097186251025353771552365084672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (657285077271111362626318854232459132242169169135844205735569631255773657243792609942119939769522178085901998497578468446998692626953125 : Int) * (73749195908974628818175874137118319783634013015833707220414979297086700748782618966888753795776750482655166416900230737097186251025353771552365084672 : Int) = (657285077271111362626318854232459132242169169135844205735569631255773657243792609942119939769522178085901998497578468446998692626953125 : Int) * 1 * 147498391817949257636351748274236639567268026031667414440829958594173401497565237933777507591553500965310332833800461474194372502050707543104730169344 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogP6) / ((1 : Rat) - (q11EdgeS004G020082P04LogY ^ 2)))) = N3.frac (657285077271111362626318854232459132242169169135844205735569631255773657243792609942119939769522178085901998497578468446998692626953125) (73749195908974628818175874137118319783634013015833707220414979297086700748782618966888753795776750482655166416900230737097186251025353771552365084672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G020082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G020082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G020082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G020082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1287307668137 : Int) * 137438953472 - (160913458517 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS004G020082P04LogUp - q11EdgeS004G020082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1287307668136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (160913458517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1287307668136 : Int) = (1 : Int) * 1099511627776 * (160913458517 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G020082P04LogUp - q11EdgeS004G020082P04LogDown) / q11EdgeS004G020082P04LogDown) = N3.frac (1) (1287307668136) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (128385450761404759937849358007942033449282242622586664530122383344658781690485845033410121883053764490918211058010871900568726953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (73749195908974628818175874137118319783634013015833707220414979297086700748782618966888753795776750482655166416900230737097186251025353771552365084672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (811241154998720916999934615508301517619974143174170779424564772267953708236608808635776291753544255309206830585902538108069048761278891487076015931392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((20244697567460648374573760411576703937246679612088541127893651943962654875709117571724400837120859321810107044611422803581662680 : Int) * 73749195908974628818175874137118319783634013015833707220414979297086700748782618966888753795776750482655166416900230737097186251025353771552365084672 - (657285077271111362626318854232459132242169169135844205735569631255773657243792609942119939769522178085901998497578468446998692626953125 : Int) * 128385450761404759937849358007942033449282242622586664530122383344658781690485845033410121883053764490918211058010871900568726953) * (811241154998720916999934615508301517619974143174170779424564772267953708236608808635776291753544255309206830585902538108069048761278891487076015931392 : Int) = (127922063908528385036315574280559909423779798293723478661516194950560716350756615604615361976784498839825195707918008017068387966255171295684344711145 : Int) * 128385450761404759937849358007942033449282242622586664530122383344658781690485845033410121883053764490918211058010871900568726953 * 73749195908974628818175874137118319783634013015833707220414979297086700748782618966888753795776750482655166416900230737097186251025353771552365084672 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogP6) / ((1 : Rat) - (q11EdgeS004G020082P04LogY ^ 2))))) = N3.frac (127922063908528385036315574280559909423779798293723478661516194950560716350756615604615361976784498839825195707918008017068387966255171295684344711145) (811241154998720916999934615508301517619974143174170779424564772267953708236608808635776291753544255309206830585902538108069048761278891487076015931392) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G020082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (811241154998720916999934615508301517619974143174170779424564772267953708236608808635776291753544255309206830585902538108069048761278891487076015931392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (386829926967010935306517894510412939844119140231213941299707780965782980078033832853210588337680938391307273190451878599199795132293172591722496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((127922063908528385036315574280559909423779798293723478661516194950560716350756615604615361976784498839825195707918008017068387966255171295684344711145 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 811241154998720916999934615508301517619974143174170779424564772267953708236608808635776291753544255309206830585902538108069048761278891487076015931392) * (386829926967010935306517894510412939844119140231213941299707780965782980078033832853210588337680938391307273190451878599199795132293172591722496000000000000000000000 : Int) = (329128066659014402298640038162842624951052669202644015444400694457398897268124706299611953027228570821062632518191701804538765172742121418243532687180512081080872957 : Int) * 811241154998720916999934615508301517619974143174170779424564772267953708236608808635776291753544255309206830585902538108069048761278891487076015931392 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogP6) / ((1 : Rat) - (q11EdgeS004G020082P04LogY ^ 2))))) + ((q11EdgeS004G020082P04LogK : Rat) * L2.lo)) = N3.frac (329128066659014402298640038162842624951052669202644015444400694457398897268124706299611953027228570821062632518191701804538765172742121418243532687180512081080872957) (386829926967010935306517894510412939844119140231213941299707780965782980078033832853210588337680938391307273190451878599199795132293172591722496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (128385450761404759937849358007942033449282242622586664530122383344658781690485845033410121883053764490918211058010871900568726953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (73749195908974628818175874137118319783634013015833707220414979297086700748782618966888753795776750482655166416900230737097186251025353771552365084672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (811241154998720916999934615508301517619974143174170779424564772267953708236608808635776291753544255309206830585902538108069048761278891487076015931392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((20244697567460648374573760411576703937246679612088541127893651943962654875709117571724400837120859321810107044611422803581662680 : Int) * 73749195908974628818175874137118319783634013015833707220414979297086700748782618966888753795776750482655166416900230737097186251025353771552365084672 + (657285077271111362626318854232459132242169169135844205735569631255773657243792609942119939769522178085901998497578468446998692626953125 : Int) * 128385450761404759937849358007942033449282242622586664530122383344658781690485845033410121883053764490918211058010871900568726953) * (811241154998720916999934615508301517619974143174170779424564772267953708236608808635776291753544255309206830585902538108069048761278891487076015931392 : Int) = (127922063908542845308015538730537688438572912394632806383237183523086898882644242625074725414203225478500125195835897861035334692561005266922137679895 : Int) * 128385450761404759937849358007942033449282242622586664530122383344658781690485845033410121883053764490918211058010871900568726953 * 73749195908974628818175874137118319783634013015833707220414979297086700748782618966888753795776750482655166416900230737097186251025353771552365084672 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogP6) / ((1 : Rat) - (q11EdgeS004G020082P04LogY ^ 2))))) = N3.frac (127922063908542845308015538730537688438572912394632806383237183523086898882644242625074725414203225478500125195835897861035334692561005266922137679895) (811241154998720916999934615508301517619974143174170779424564772267953708236608808635776291753544255309206830585902538108069048761278891487076015931392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (811241154998720916999934615508301517619974143174170779424564772267953708236608808635776291753544255309206830585902538108069048761278891487076015931392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1287307668136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (16555941938749406469386420724659214645305594758656546518868668821794973637481812421138291668439678679779731236446990573634062219617936560960735019008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((127922063908542845308015538730537688438572912394632806383237183523086898882644242625074725414203225478500125195835897861035334692561005266922137679895 : Int) * 1287307668136 + (1 : Int) * 811241154998720916999934615508301517619974143174170779424564772267953708236608808635776291753544255309206830585902538108069048761278891487076015931392) * (16555941938749406469386420724659214645305594758656546518868668821794973637481812421138291668439678679779731236446990573634062219617936560960735019008 : Int) = (2610654365493327136019033192587108370121749389789670224887931955166965256341844824736565015421510036024039636185529806038738194976472714976568144583 : Int) * 811241154998720916999934615508301517619974143174170779424564772267953708236608808635776291753544255309206830585902538108069048761278891487076015931392 * 1287307668136 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogP6) / ((1 : Rat) - (q11EdgeS004G020082P04LogY ^ 2))))) + ((q11EdgeS004G020082P04LogUp - q11EdgeS004G020082P04LogDown) / q11EdgeS004G020082P04LogDown)) = N3.frac (2610654365493327136019033192587108370121749389789670224887931955166965256341844824736565015421510036024039636185529806038738194976472714976568144583) (16555941938749406469386420724659214645305594758656546518868668821794973637481812421138291668439678679779731236446990573634062219617936560960735019008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G020082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (16555941938749406469386420724659214645305594758656546518868668821794973637481812421138291668439678679779731236446990573634062219617936560960735019008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7894488305449202761357508051232917139675900821045182475504240427873122042408853731698175272197570171251168840621466910187750921067207603912704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2610654365493327136019033192587108370121749389789670224887931955166965256341844824736565015421510036024039636185529806038738194976472714976568144583 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 16555941938749406469386420724659214645305594758656546518868668821794973637481812421138291668439678679779731236446990573634062219617936560960735019008) * (7894488305449202761357508051232917139675900821045182475504240427873122042408853731698175272197570171251168840621466910187750921067207603912704000000000000000000000 : Int) = (6716899319577995771669133309193911437896182232926251607553017384456301360160093985240197512588350660835204461815087265451889338568515969225706611206767648223468147 : Int) * 16555941938749406469386420724659214645305594758656546518868668821794973637481812421138291668439678679779731236446990573634062219617936560960735019008 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogP6) / ((1 : Rat) - (q11EdgeS004G020082P04LogY ^ 2))))) + ((q11EdgeS004G020082P04LogUp - q11EdgeS004G020082P04LogDown) / q11EdgeS004G020082P04LogDown)) + ((q11EdgeS004G020082P04LogK : Rat) * L2.hi)) = N3.frac (6716899319577995771669133309193911437896182232926251607553017384456301360160093985240197512588350660835204461815087265451889338568515969225706611206767648223468147) (7894488305449202761357508051232917139675900821045182475504240427873122042408853731698175272197570171251168840621466910187750921067207603912704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (386829926967010935306517894510412939844119140231213941299707780965782980078033832853210588337680938391307273190451878599199795132293172591722496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (935501912058 : Int) * 386829926967010935306517894510412939844119140231213941299707780965782980078033832853210588337680938391307273190451878599199795132293172591722496000000000000000000000 ≤ (329128066659014402298640038162842624951052669202644015444400694457398897268124706299611953027228570821062632518191701804538765172742121418243532687180512081080872957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125532746962993807030208103930204486653111123995088857489246886149222663055376996082903118873019230254773564534515304952563724276985935934251478214463918450128453632 rfl
  have hInt114 : (329128066659014402298640038162842624951052669202644015444400694457398897268124706299611953027228570821062632518191701804538765172742121418243532687180512081080872957 : Int) * 1099511627776 < ((935501912058 : Int)+1) * 386829926967010935306517894510412939844119140231213941299707780965782980078033832853210588337680938391307273190451878599199795132293172591722496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261297180004017128276309790580208453191008016236125083810460894816560317022656836770307469464661708136533708655936573646636070855307236657471017785536081549871546367 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogP6) / ((1 : Rat) - (q11EdgeS004G020082P04LogY ^ 2))))) + ((q11EdgeS004G020082P04LogK : Rat) * L2.lo))) = N3.frac (935501912058) 1099511627776 := root129_rdn_cert (935501912058 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7894488305449202761357508051232917139675900821045182475504240427873122042408853731698175272197570171251168840621466910187750921067207603912704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((935501912060 : Int)-1) * 7894488305449202761357508051232917139675900821045182475504240427873122042408853731698175272197570171251168840621466910187750921067207603912704000000000000000000000 < (6716899319577995771669133309193911437896182232926251607553017384456301360160093985240197512588350660835204461815087265451889338568515969225706611206767648223468147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564944152442528883058154982497670169657096117979030166219959922685821434496141191624008090708426756060110430455641524877872723768476710860324605600816912056451071 rfl
  have hInt118 : (6716899319577995771669133309193911437896182232926251607553017384456301360160093985240197512588350660835204461815087265451889338568515969225706611206767648223468147 : Int) * 1099511627776 ≤ (935501912060 : Int) * 7894488305449202761357508051232917139675900821045182475504240427873122042408853731698175272197570171251168840621466910187750921067207603912704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6329544153006673878299353068735246970018804703066152309284280505187300607912712540074167181489143415191058410165825385309878197298730893052379394399183087943548928 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogP6) / ((1 : Rat) - (q11EdgeS004G020082P04LogY ^ 2))))) + ((q11EdgeS004G020082P04LogUp - q11EdgeS004G020082P04LogDown) / q11EdgeS004G020082P04LogDown)) + ((q11EdgeS004G020082P04LogK : Rat) * L2.hi))) = N3.frac (935501912060) 1099511627776 := root129_rup_cert (935501912060 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G020082P04LogPositive.lo = N3.frac (467750956029) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G020082P04LogPositive.hi = N3.frac (233875478015) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (935501912058 : Int) * 549755813888 = (467750956029 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogP6) / ((1 : Rat) - (q11EdgeS004G020082P04LogY ^ 2))))) + ((q11EdgeS004G020082P04LogK : Rat) * L2.lo))) = q11EdgeS004G020082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (935501912060 : Int) * 274877906944 = (233875478015 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082P04LogY * q11EdgeS004G020082P04LogP6) / ((1 : Rat) - (q11EdgeS004G020082P04LogY ^ 2))))) + ((q11EdgeS004G020082P04LogUp - q11EdgeS004G020082P04LogDown) / q11EdgeS004G020082P04LogDown)) + ((q11EdgeS004G020082P04LogK : Rat) * L2.hi))) = q11EdgeS004G020082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G020082P04LogValue : QI := ⟨((467750956029 : Rat) / 549755813888), ((233875478015 : Rat) / 274877906944)⟩
theorem q11EdgeS004G020082P04LogValue_exact : logI q11EdgeS004G020082P04LogArgument = q11EdgeS004G020082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G020082P04LogArgument q11EdgeS004G020082P04LogK q11EdgeS004G020082P04LogPositive q11EdgeS004G020082P04LogValue q11EdgeS004G020082P04LogK_exact q11EdgeS004G020082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P04LogArgument = N3.frac (77625537082413696839176138015929899181752521) (33150653393527298359355878426495338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33150653393527298359355878426495338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33150653393527298359355878426495338024999999 rfl
  have hInt7 : (0 : Int) * 33150653393527298359355878426495338025000000 < (77625537082413696839176138015929899181752521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77625537082413696839176138015929899181752520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G020082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P04LogPositive.lo = N3.frac (467750956029) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G020082P04LogPositive.hi = N3.frac (233875478015) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G020082P04LogValue.lo = N3.frac (467750956029) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G020082P04LogValue.hi = N3.frac (233875478015) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (467750956029 : Int) * 549755813888 = (467750956029 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G020082P04LogPositive.lo = q11EdgeS004G020082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (233875478015 : Int) * 274877906944 = (233875478015 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G020082P04LogPositive.hi = q11EdgeS004G020082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G020082P04AtanMagnitude : Rat := ((7599954099180201429539 : Rat) / 4457155457550000000000)
def q11EdgeS004G020082P04AtanReduced : Rat := ((4457155457550000000000 : Rat) / 7599954099180201429539)
def q11EdgeS004G020082P04AtanRatio : Rat := ((1314356815919798570461 : Rat) / 19657063655910402859078)
def q11EdgeS004G020082P04AtanDown : Rat := ((73518132079 : Rat) / 1099511627776)
def q11EdgeS004G020082P04AtanUp : Rat := ((4594883255 : Rat) / 68719476736)
def q11EdgeS004G020082P04AtanIndex : Nat := 2
theorem q11EdgeS004G020082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G020082P04AtanArgument = q11EdgeS004G020082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G020082P04AtanArgument = N3.frac (7599954099180201429539) (4457155457550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt5 : (0 : Int) * 4457155457550000000000 ≤ (7599954099180201429539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7599954099180201429539 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G020082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G020082P04AtanMagnitude = N3.frac (7599954099180201429539) (4457155457550000000000) := rfl
  have hInt8 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7599954099180201429539 : Int) * 4457155457550000000000 = (7599954099180201429539 : Int) * 4457155457550000000000 := rfl
  have hBridge11 : q11EdgeS004G020082P04AtanArgument = q11EdgeS004G020082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G020082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G020082P04AtanMagnitude = q11EdgeS004G020082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G020082P04AtanMagnitude = N3.frac (7599954099180201429539) (4457155457550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt5 : (1 : Int) * 4457155457550000000000 < (7599954099180201429539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3142798641630201429538 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G020082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7599954099180201429539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7599954099180201429539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4457155457550000000000 * (7599954099180201429539 : Int) = (4457155457550000000000 : Int) * 1 * (7599954099180201429539 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G020082P04AtanMagnitude) = N3.frac (4457155457550000000000) (7599954099180201429539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G020082P04AtanReduced = N3.frac (4457155457550000000000) (7599954099180201429539) := rfl
  have hInt14 : (7599954099180201429539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7599954099180201429539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4457155457550000000000 : Int) * 7599954099180201429539 = (4457155457550000000000 : Int) * 7599954099180201429539 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G020082P04AtanMagnitude) = q11EdgeS004G020082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G020082P04AtanIndex_exact : atIdx q11EdgeS004G020082P04AtanReduced = q11EdgeS004G020082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G020082P04AtanReduced = N3.frac (4457155457550000000000) (7599954099180201429539) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7599954099180201429539 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7599954099180201429538 rfl
  have hInt12 : (1 : Int) * 7599954099180201429539 ≤ (4457155457550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28057289561219798570461 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7599954099180201429539 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7599954099180201429538 rfl
  have hInt24 : (3 : Int) * 7599954099180201429539 ≤ (4457155457550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12857381362859395711383 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (7599954099180201429539 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7599954099180201429538 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (4457155457550000000000 : Int) * 8 < (5 : Int) * 7599954099180201429539 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2342526835501007147694 rfl
  have hBridge37 : q11EdgeS004G020082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G020082P04AtanIndex]
theorem q11EdgeS004G020082P04AtanRatio_exact : (q11EdgeS004G020082P04AtanReduced - (q11EdgeS004G020082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G020082P04AtanReduced * ((q11EdgeS004G020082P04AtanIndex : Rat) / 4)) = q11EdgeS004G020082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G020082P04AtanReduced = N3.frac (4457155457550000000000) (7599954099180201429539) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G020082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G020082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G020082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G020082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7599954099180201429539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15199908198360402859078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4457155457550000000000 : Int) * 2 - (1 : Int) * 7599954099180201429539) * (15199908198360402859078 : Int) = (1314356815919798570461 : Int) * 7599954099180201429539 * 2 := rfl
  have hBridge16 : (q11EdgeS004G020082P04AtanReduced - ((q11EdgeS004G020082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1314356815919798570461) (15199908198360402859078) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7599954099180201429539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7599954099180201429539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4457155457550000000000 : Int) * (1 : Int) * (7599954099180201429539 : Int) = (2228577728775000000000 : Int) * 7599954099180201429539 * 2 := rfl
  have hBridge22 : (q11EdgeS004G020082P04AtanReduced * ((q11EdgeS004G020082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2228577728775000000000) (7599954099180201429539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7599954099180201429539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7599954099180201429539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7599954099180201429539 + (2228577728775000000000 : Int) * 1) * (7599954099180201429539 : Int) = (9828531827955201429539 : Int) * 1 * 7599954099180201429539 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G020082P04AtanReduced * ((q11EdgeS004G020082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9828531827955201429539) (7599954099180201429539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15199908198360402859078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7599954099180201429539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19657063655910402859078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9828531827955201429539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1314356815919798570461 : Int) * 7599954099180201429539 * (19657063655910402859078 : Int) = (1314356815919798570461 : Int) * 15199908198360402859078 * (9828531827955201429539 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082P04AtanReduced - ((q11EdgeS004G020082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P04AtanReduced * ((q11EdgeS004G020082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1314356815919798570461) (19657063655910402859078) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G020082P04AtanRatio = N3.frac (1314356815919798570461) (19657063655910402859078) := rfl
  have hInt35 : (19657063655910402859078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19657063655910402859078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1314356815919798570461 : Int) * 19657063655910402859078 = (1314356815919798570461 : Int) * 19657063655910402859078 := rfl
  have hBridge38 : ((q11EdgeS004G020082P04AtanReduced - ((q11EdgeS004G020082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P04AtanReduced * ((q11EdgeS004G020082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G020082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G020082P04AtanDown_exact : rdn q11EdgeS004G020082P04AtanRatio = q11EdgeS004G020082P04AtanDown := by
  have hBridge1 : q11EdgeS004G020082P04AtanRatio = N3.frac (1314356815919798570461) (19657063655910402859078) := rfl
  have hInt2 : 0 < (19657063655910402859078 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73518132079 : Int) * 19657063655910402859078 ≤ (1314356815919798570461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9926510489816312561574 rfl
  have hInt4 : (1314356815919798570461 : Int) * 1099511627776 < ((73518132079 : Int)+1) * 19657063655910402859078 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9730553166094090297503 rfl
  have hBridge5 : (rdn q11EdgeS004G020082P04AtanRatio) = N3.frac (73518132079) 1099511627776 := root129_rdn_cert (73518132079 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P04AtanDown = N3.frac (73518132079) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73518132079 : Int) * 1099511627776 = (73518132079 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G020082P04AtanRatio) = q11EdgeS004G020082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G020082P04AtanUp_exact : rup q11EdgeS004G020082P04AtanRatio = q11EdgeS004G020082P04AtanUp := by
  have hBridge1 : q11EdgeS004G020082P04AtanRatio = N3.frac (1314356815919798570461) (19657063655910402859078) := rfl
  have hInt2 : 0 < (19657063655910402859078 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73518132080 : Int)-1) * 19657063655910402859078 < (1314356815919798570461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9926510489816312561573 rfl
  have hInt4 : (1314356815919798570461 : Int) * 1099511627776 ≤ (73518132080 : Int) * 19657063655910402859078 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9730553166094090297504 rfl
  have hBridge5 : (rup q11EdgeS004G020082P04AtanRatio) = N3.frac (73518132080) 1099511627776 := root129_rup_cert (73518132080 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P04AtanUp = N3.frac (4594883255) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73518132080 : Int) * 68719476736 = (4594883255 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G020082P04AtanRatio) = q11EdgeS004G020082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G020082P04AtanH0 : Rat := ((1276313886343280219526502847994856002885425290353507363562837882428038482305357009766746004273519359791421624242300267045299 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G020082P04AtanH1 : Rat := ((351495453321927874604783484286584017022218254112959848647241991271988117637453780206391274365982381 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G020082P04AtanH2 : Rat := ((174361201837656169265178711275345769486463148515742404268100468627812678899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G020082P04AtanH3 : Rat := ((144187373572844601938245957173193574293464956573695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G020082P04AtanH4 : Rat := ((13249539774061453322007767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G020082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P04AtanP1 : Rat := ((5404915744385288862241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G020082P04AtanP2 : Rat := ((29213114203903981211176903551974964275542081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G020082P04AtanP3 : Rat := ((157894420903206141846708796178503597028832773325663493212007463521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G020082P04AtanP4 : Rat := ((853406041490336537928771469029682816651832298132226781014513810496242556843606401810561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G020082P04AtanP5 : Rat := ((4612587750004645020465077468231308361049102415307466997659087952689445734080701965216929133101198930107927201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G020082P04AtanP6 : Rat := ((24930648152358820630428963232623134252761895622607194087136114641891638598451890001265585345083985025060778735585042294608145717441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G020082P04AtanH6_exact : hsum (-q11EdgeS004G020082P04AtanDown ^ 2) 6 0 = q11EdgeS004G020082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G020082P04AtanDown = N3.frac (73518132079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73518132079 : Int) * (73518132079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5404915744385288862241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P04AtanDown ^ 2) = (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) := pow_two q11EdgeS004G020082P04AtanDown
  have hBridge8 : (q11EdgeS004G020082P04AtanDown ^ 2) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P04AtanDown ^ 2)) = N3.frac (-5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G020082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G020082P04AtanH5_exact : hsum (-q11EdgeS004G020082P04AtanDown ^ 2) 5 1 = q11EdgeS004G020082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G020082P04AtanDown = N3.frac (73518132079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73518132079 : Int) * (73518132079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5404915744385288862241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P04AtanDown ^ 2) = (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) := pow_two q11EdgeS004G020082P04AtanDown
  have hBridge8 : (q11EdgeS004G020082P04AtanDown ^ 2) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P04AtanDown ^ 2)) = N3.frac (-5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5404915744385288862241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH6)) = q11EdgeS004G020082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P04AtanDown ^ 2) 5 0 q11EdgeS004G020082P04AtanH6 q11EdgeS004G020082P04AtanH5 q11EdgeS004G020082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4e2a4632180d1a69 : q11EdgeS004G020082P04AtanH4 = N3.frac (13249539774061453322007767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P04AtanH4_exact : hsum (-q11EdgeS004G020082P04AtanDown ^ 2) 4 2 = q11EdgeS004G020082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G020082P04AtanDown = N3.frac (73518132079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73518132079 : Int) * (73518132079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5404915744385288862241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P04AtanDown ^ 2) = (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) := pow_two q11EdgeS004G020082P04AtanDown
  have hBridge8 : (q11EdgeS004G020082P04AtanDown ^ 2) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P04AtanDown ^ 2)) = N3.frac (-5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P04AtanH4 = N3.frac (13249539774061453322007767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e2a4632180d1a69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5404915744385288862241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5404915744385288862241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH5) = N3.frac (-5404915744385288862241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5404915744385288862241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13249539774061453322007767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH5)) = N3.frac (13249539774061453322007767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13249539774061453322007767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13249539774061453322007767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH5)) = q11EdgeS004G020082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P04AtanDown ^ 2) 4 1 q11EdgeS004G020082P04AtanH5 q11EdgeS004G020082P04AtanH4 q11EdgeS004G020082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ead739e16b28d5da : q11EdgeS004G020082P04AtanH3 = N3.frac (144187373572844601938245957173193574293464956573695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P04AtanH3_exact : hsum (-q11EdgeS004G020082P04AtanDown ^ 2) 3 3 = q11EdgeS004G020082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G020082P04AtanDown = N3.frac (73518132079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73518132079 : Int) * (73518132079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5404915744385288862241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P04AtanDown ^ 2) = (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) := pow_two q11EdgeS004G020082P04AtanDown
  have hBridge8 : (q11EdgeS004G020082P04AtanDown ^ 2) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P04AtanDown ^ 2)) = N3.frac (-5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P04AtanH3 = N3.frac (144187373572844601938245957173193574293464956573695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ead739e16b28d5da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P04AtanH4 = N3.frac (13249539774061453322007767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e2a4632180d1a69
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5404915744385288862241 : Int) * (13249539774061453322007767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-71612646130683851988405895102634950353195025847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH4) = N3.frac (-71612646130683851988405895102634950353195025847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-71612646130683851988405895102634950353195025847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144187373572844601938245957173193574293464956573695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH4)) = N3.frac (144187373572844601938245957173193574293464956573695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144187373572844601938245957173193574293464956573695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144187373572844601938245957173193574293464956573695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH4)) = q11EdgeS004G020082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P04AtanDown ^ 2) 3 2 q11EdgeS004G020082P04AtanH4 q11EdgeS004G020082P04AtanH3 q11EdgeS004G020082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3a01d4a2a8c0b5e6 : q11EdgeS004G020082P04AtanH2 = N3.frac (174361201837656169265178711275345769486463148515742404268100468627812678899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P04AtanH2_exact : hsum (-q11EdgeS004G020082P04AtanDown ^ 2) 2 4 = q11EdgeS004G020082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G020082P04AtanDown = N3.frac (73518132079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73518132079 : Int) * (73518132079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5404915744385288862241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P04AtanDown ^ 2) = (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) := pow_two q11EdgeS004G020082P04AtanDown
  have hBridge8 : (q11EdgeS004G020082P04AtanDown ^ 2) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P04AtanDown ^ 2)) = N3.frac (-5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P04AtanH2 = N3.frac (174361201837656169265178711275345769486463148515742404268100468627812678899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a01d4a2a8c0b5e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P04AtanH3 = N3.frac (144187373572844601938245957173193574293464956573695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ead739e16b28d5da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5404915744385288862241 : Int) * (144187373572844601938245957173193574293464956573695 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-111331515080775872713548259640632716091551454988774517187709060031335785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH3) = N3.frac (-111331515080775872713548259640632716091551454988774517187709060031335785) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-111331515080775872713548259640632716091551454988774517187709060031335785 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174361201837656169265178711275345769486463148515742404268100468627812678899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH3)) = N3.frac (174361201837656169265178711275345769486463148515742404268100468627812678899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174361201837656169265178711275345769486463148515742404268100468627812678899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174361201837656169265178711275345769486463148515742404268100468627812678899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH3)) = q11EdgeS004G020082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P04AtanDown ^ 2) 2 3 q11EdgeS004G020082P04AtanH3 q11EdgeS004G020082P04AtanH2 q11EdgeS004G020082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fb91a440ea13d98b : q11EdgeS004G020082P04AtanH1 = N3.frac (351495453321927874604783484286584017022218254112959848647241991271988117637453780206391274365982381) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P04AtanH1_exact : hsum (-q11EdgeS004G020082P04AtanDown ^ 2) 1 5 = q11EdgeS004G020082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G020082P04AtanDown = N3.frac (73518132079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73518132079 : Int) * (73518132079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5404915744385288862241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P04AtanDown ^ 2) = (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) := pow_two q11EdgeS004G020082P04AtanDown
  have hBridge8 : (q11EdgeS004G020082P04AtanDown ^ 2) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P04AtanDown ^ 2)) = N3.frac (-5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P04AtanH1 = N3.frac (351495453321927874604783484286584017022218254112959848647241991271988117637453780206391274365982381) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb91a440ea13d98b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P04AtanH2 = N3.frac (174361201837656169265178711275345769486463148515742404268100468627812678899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a01d4a2a8c0b5e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-5404915744385288862241 : Int) * (174361201837656169265178711275345769486463148515742404268100468627812678899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-942407605022288990395097231392081887227992075887858394019874018678137116351910547397469978552659 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH2) = N3.frac (-942407605022288990395097231392081887227992075887858394019874018678137116351910547397469978552659) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-942407605022288990395097231392081887227992075887858394019874018678137116351910547397469978552659 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351495453321927874604783484286584017022218254112959848647241991271988117637453780206391274365982381 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH2)) = N3.frac (351495453321927874604783484286584017022218254112959848647241991271988117637453780206391274365982381) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351495453321927874604783484286584017022218254112959848647241991271988117637453780206391274365982381 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351495453321927874604783484286584017022218254112959848647241991271988117637453780206391274365982381 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH2)) = q11EdgeS004G020082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P04AtanDown ^ 2) 1 4 q11EdgeS004G020082P04AtanH2 q11EdgeS004G020082P04AtanH1 q11EdgeS004G020082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_74735bc1dbdd72bd : q11EdgeS004G020082P04AtanH0 = N3.frac (1276313886343280219526502847994856002885425290353507363562837882428038482305357009766746004273519359791421624242300267045299) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P04AtanH0_exact : hsum (-q11EdgeS004G020082P04AtanDown ^ 2) 0 6 = q11EdgeS004G020082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G020082P04AtanDown = N3.frac (73518132079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73518132079 : Int) * (73518132079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5404915744385288862241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P04AtanDown ^ 2) = (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) := pow_two q11EdgeS004G020082P04AtanDown
  have hBridge8 : (q11EdgeS004G020082P04AtanDown ^ 2) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P04AtanDown ^ 2)) = N3.frac (-5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P04AtanH0 = N3.frac (1276313886343280219526502847994856002885425290353507363562837882428038482305357009766746004273519359791421624242300267045299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_74735bc1dbdd72bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P04AtanH1 = N3.frac (351495453321927874604783484286584017022218254112959848647241991271988117637453780206391274365982381) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb91a440ea13d98b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-5404915744385288862241 : Int) * (351495453321927874604783484286584017022218254112959848647241991271988117637453780206391274365982381 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1899803309739532353177142146634874907779077096958275288338499059582090592979381574928445600148866769350445884209742175821 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH1) = N3.frac (-1899803309739532353177142146634874907779077096958275288338499059582090592979381574928445600148866769350445884209742175821) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1899803309739532353177142146634874907779077096958275288338499059582090592979381574928445600148866769350445884209742175821 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276313886343280219526502847994856002885425290353507363562837882428038482305357009766746004273519359791421624242300267045299 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH1)) = N3.frac (1276313886343280219526502847994856002885425290353507363562837882428038482305357009766746004273519359791421624242300267045299) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276313886343280219526502847994856002885425290353507363562837882428038482305357009766746004273519359791421624242300267045299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276313886343280219526502847994856002885425290353507363562837882428038482305357009766746004273519359791421624242300267045299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P04AtanDown ^ 2)) * q11EdgeS004G020082P04AtanH1)) = q11EdgeS004G020082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P04AtanDown ^ 2) 0 5 q11EdgeS004G020082P04AtanH1 q11EdgeS004G020082P04AtanH0 q11EdgeS004G020082P04AtanH1_exact hBridge33
theorem q11EdgeS004G020082P04AtanP0_exact : (q11EdgeS004G020082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G020082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1db4851022a6840f : q11EdgeS004G020082P04AtanP1 = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P04AtanP1_exact : (q11EdgeS004G020082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G020082P04AtanP1 = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1db4851022a6840f
  have hBridge2 : q11EdgeS004G020082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P04AtanDown = N3.frac (73518132079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73518132079 : Int) * (73518132079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5404915744385288862241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P04AtanDown ^ 2) = (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) := pow_two q11EdgeS004G020082P04AtanDown
  have hBridge10 : (q11EdgeS004G020082P04AtanDown ^ 2) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5404915744385288862241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5404915744385288862241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P04AtanP0 * (q11EdgeS004G020082P04AtanDown ^ 2)) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5404915744385288862241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5404915744385288862241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P04AtanP0 * (q11EdgeS004G020082P04AtanDown ^ 2)) = q11EdgeS004G020082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P04AtanDown ^ 2) 0 q11EdgeS004G020082P04AtanP0 q11EdgeS004G020082P04AtanP1 q11EdgeS004G020082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5ee01aad009c80d2 : q11EdgeS004G020082P04AtanP2 = N3.frac (29213114203903981211176903551974964275542081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P04AtanP2_exact : (q11EdgeS004G020082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G020082P04AtanP2 = N3.frac (29213114203903981211176903551974964275542081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ee01aad009c80d2
  have hBridge2 : q11EdgeS004G020082P04AtanP1 = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1db4851022a6840f
  have hBridge3 : q11EdgeS004G020082P04AtanDown = N3.frac (73518132079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73518132079 : Int) * (73518132079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5404915744385288862241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P04AtanDown ^ 2) = (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) := pow_two q11EdgeS004G020082P04AtanDown
  have hBridge10 : (q11EdgeS004G020082P04AtanDown ^ 2) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5404915744385288862241 : Int) * (5404915744385288862241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (29213114203903981211176903551974964275542081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P04AtanP1 * (q11EdgeS004G020082P04AtanDown ^ 2)) = N3.frac (29213114203903981211176903551974964275542081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29213114203903981211176903551974964275542081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (29213114203903981211176903551974964275542081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P04AtanP1 * (q11EdgeS004G020082P04AtanDown ^ 2)) = q11EdgeS004G020082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P04AtanDown ^ 2) 1 q11EdgeS004G020082P04AtanP1 q11EdgeS004G020082P04AtanP2 q11EdgeS004G020082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a9cc9329b18e37c1 : q11EdgeS004G020082P04AtanP3 = N3.frac (157894420903206141846708796178503597028832773325663493212007463521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P04AtanP3_exact : (q11EdgeS004G020082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G020082P04AtanP3 = N3.frac (157894420903206141846708796178503597028832773325663493212007463521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a9cc9329b18e37c1
  have hBridge2 : q11EdgeS004G020082P04AtanP2 = N3.frac (29213114203903981211176903551974964275542081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ee01aad009c80d2
  have hBridge3 : q11EdgeS004G020082P04AtanDown = N3.frac (73518132079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73518132079 : Int) * (73518132079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5404915744385288862241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P04AtanDown ^ 2) = (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) := pow_two q11EdgeS004G020082P04AtanDown
  have hBridge10 : (q11EdgeS004G020082P04AtanDown ^ 2) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29213114203903981211176903551974964275542081 : Int) * (5404915744385288862241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (157894420903206141846708796178503597028832773325663493212007463521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P04AtanP2 * (q11EdgeS004G020082P04AtanDown ^ 2)) = N3.frac (157894420903206141846708796178503597028832773325663493212007463521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157894420903206141846708796178503597028832773325663493212007463521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (157894420903206141846708796178503597028832773325663493212007463521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P04AtanP2 * (q11EdgeS004G020082P04AtanDown ^ 2)) = q11EdgeS004G020082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P04AtanDown ^ 2) 2 q11EdgeS004G020082P04AtanP2 q11EdgeS004G020082P04AtanP3 q11EdgeS004G020082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dac76258aa8d31d1 : q11EdgeS004G020082P04AtanP4 = N3.frac (853406041490336537928771469029682816651832298132226781014513810496242556843606401810561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P04AtanP4_exact : (q11EdgeS004G020082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G020082P04AtanP4 = N3.frac (853406041490336537928771469029682816651832298132226781014513810496242556843606401810561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dac76258aa8d31d1
  have hBridge2 : q11EdgeS004G020082P04AtanP3 = N3.frac (157894420903206141846708796178503597028832773325663493212007463521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a9cc9329b18e37c1
  have hBridge3 : q11EdgeS004G020082P04AtanDown = N3.frac (73518132079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73518132079 : Int) * (73518132079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5404915744385288862241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P04AtanDown ^ 2) = (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) := pow_two q11EdgeS004G020082P04AtanDown
  have hBridge10 : (q11EdgeS004G020082P04AtanDown ^ 2) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (157894420903206141846708796178503597028832773325663493212007463521 : Int) * (5404915744385288862241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (853406041490336537928771469029682816651832298132226781014513810496242556843606401810561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P04AtanP3 * (q11EdgeS004G020082P04AtanDown ^ 2)) = N3.frac (853406041490336537928771469029682816651832298132226781014513810496242556843606401810561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (853406041490336537928771469029682816651832298132226781014513810496242556843606401810561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (853406041490336537928771469029682816651832298132226781014513810496242556843606401810561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P04AtanP3 * (q11EdgeS004G020082P04AtanDown ^ 2)) = q11EdgeS004G020082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P04AtanDown ^ 2) 3 q11EdgeS004G020082P04AtanP3 q11EdgeS004G020082P04AtanP4 q11EdgeS004G020082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ba11a957125b5683 : q11EdgeS004G020082P04AtanP5 = N3.frac (4612587750004645020465077468231308361049102415307466997659087952689445734080701965216929133101198930107927201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P04AtanP5_exact : (q11EdgeS004G020082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G020082P04AtanP5 = N3.frac (4612587750004645020465077468231308361049102415307466997659087952689445734080701965216929133101198930107927201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ba11a957125b5683
  have hBridge2 : q11EdgeS004G020082P04AtanP4 = N3.frac (853406041490336537928771469029682816651832298132226781014513810496242556843606401810561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dac76258aa8d31d1
  have hBridge3 : q11EdgeS004G020082P04AtanDown = N3.frac (73518132079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73518132079 : Int) * (73518132079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5404915744385288862241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P04AtanDown ^ 2) = (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) := pow_two q11EdgeS004G020082P04AtanDown
  have hBridge10 : (q11EdgeS004G020082P04AtanDown ^ 2) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (853406041490336537928771469029682816651832298132226781014513810496242556843606401810561 : Int) * (5404915744385288862241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4612587750004645020465077468231308361049102415307466997659087952689445734080701965216929133101198930107927201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P04AtanP4 * (q11EdgeS004G020082P04AtanDown ^ 2)) = N3.frac (4612587750004645020465077468231308361049102415307466997659087952689445734080701965216929133101198930107927201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4612587750004645020465077468231308361049102415307466997659087952689445734080701965216929133101198930107927201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4612587750004645020465077468231308361049102415307466997659087952689445734080701965216929133101198930107927201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P04AtanP4 * (q11EdgeS004G020082P04AtanDown ^ 2)) = q11EdgeS004G020082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P04AtanDown ^ 2) 4 q11EdgeS004G020082P04AtanP4 q11EdgeS004G020082P04AtanP5 q11EdgeS004G020082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_39690a18b489497c : q11EdgeS004G020082P04AtanP6 = N3.frac (24930648152358820630428963232623134252761895622607194087136114641891638598451890001265585345083985025060778735585042294608145717441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G020082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P04AtanP6_exact : (q11EdgeS004G020082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G020082P04AtanP6 = N3.frac (24930648152358820630428963232623134252761895622607194087136114641891638598451890001265585345083985025060778735585042294608145717441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_39690a18b489497c
  have hBridge2 : q11EdgeS004G020082P04AtanP5 = N3.frac (4612587750004645020465077468231308361049102415307466997659087952689445734080701965216929133101198930107927201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ba11a957125b5683
  have hBridge3 : q11EdgeS004G020082P04AtanDown = N3.frac (73518132079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73518132079 : Int) * (73518132079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5404915744385288862241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P04AtanDown ^ 2) = (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanDown) := pow_two q11EdgeS004G020082P04AtanDown
  have hBridge10 : (q11EdgeS004G020082P04AtanDown ^ 2) = N3.frac (5404915744385288862241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4612587750004645020465077468231308361049102415307466997659087952689445734080701965216929133101198930107927201 : Int) * (5404915744385288862241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (24930648152358820630428963232623134252761895622607194087136114641891638598451890001265585345083985025060778735585042294608145717441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P04AtanP5 * (q11EdgeS004G020082P04AtanDown ^ 2)) = N3.frac (24930648152358820630428963232623134252761895622607194087136114641891638598451890001265585345083985025060778735585042294608145717441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24930648152358820630428963232623134252761895622607194087136114641891638598451890001265585345083985025060778735585042294608145717441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (24930648152358820630428963232623134252761895622607194087136114641891638598451890001265585345083985025060778735585042294608145717441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P04AtanP5 * (q11EdgeS004G020082P04AtanDown ^ 2)) = q11EdgeS004G020082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P04AtanDown ^ 2) 5 q11EdgeS004G020082P04AtanP5 q11EdgeS004G020082P04AtanP6 q11EdgeS004G020082P04AtanP5_exact hBridge19
def q11EdgeS004G020082P04AtanSeries : QI := ⟨((1474670403058573632280396597689111024653977805935626091323930061876061853991274247967312006022829048688041906613735851549827101280354126859108105085675914736543 : Rat) / (6435 * 2 ^ 520)), ((1474670403078663898727816851089211206288796540505280089615011943266997430350567497647137355641592318281808229008041713727284877381085518867461865266217262959713 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G020082P04AtanShifted : QI := ⟨((1117275304259624548029037617038323084132470688360946656014968079905650265941709008389323339020273268102322398599548461246197630233394941592543909693993975461677106597033134959 : Rat) / (613689422607421875 * 2 ^ 520)), ((223455060852308101028642067396303884145081879531447952055800590191280708200739948037494391063243214639245582053705889991856126597952972877932003530308240979417272457255035933 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS004G020082P04AtanPositive : QI := ⟨((438298452817991811256299893399850357481473343723749949598136047713651210490251527751322921728182138260373755831947055562721850986610801276556675669080757424682296677949135843 : Rat) / (122737884521484375 * 2 ^ 520)), ((2191492264091875013406204321223353960467072865764585652526972155402152888473410860531612535426785536776111212350774863152325235595604353708371642825887402810969823616506541201 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G020082P04AtanValue : QI := ⟨((1143914026483 : Rat) / 1099511627776), ((1143914026485 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1cbae7acbba0110f : q11EdgeS004G020082P04AtanSeries.lo = N3.frac (1474670403058573632280396597689111024653977805935626091323930061876061853991274247967312006022829048688041906613735851549827101280354126859108105085675914736543) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af5435e685937aee : q11EdgeS004G020082P04AtanSeries.hi = N3.frac (1474670403078663898727816851089211206288796540505280089615011943266997430350567497647137355641592318281808229008041713727284877381085518867461865266217262959713) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P04AtanSeries_exact : atser q11EdgeS004G020082P04AtanRatio = q11EdgeS004G020082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G020082P04AtanRatio q11EdgeS004G020082P04AtanDown q11EdgeS004G020082P04AtanUp q11EdgeS004G020082P04AtanH0 q11EdgeS004G020082P04AtanP6 q11EdgeS004G020082P04AtanSeries
    q11EdgeS004G020082P04AtanDown_exact q11EdgeS004G020082P04AtanUp_exact q11EdgeS004G020082P04AtanH0_exact q11EdgeS004G020082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P04AtanDown = N3.frac (73518132079) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G020082P04AtanUp = N3.frac (4594883255) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G020082P04AtanH0 = N3.frac (1276313886343280219526502847994856002885425290353507363562837882428038482305357009766746004273519359791421624242300267045299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_74735bc1dbdd72bd
  have hBridge7 : q11EdgeS004G020082P04AtanP6 = N3.frac (24930648152358820630428963232623134252761895622607194087136114641891638598451890001265585345083985025060778735585042294608145717441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_39690a18b489497c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (73518132079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73518132079 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G020082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (73518132079 : Int) * (1276313886343280219526502847994856002885425290353507363562837882428038482305357009766746004273519359791421624242300267045299 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (93832212870447069513257551219855483932716701600296078955311787456409206355019941053280125724226094735309256862222139331413262958046621 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanH0) = N3.frac (93832212870447069513257551219855483932716701600296078955311787456409206355019941053280125724226094735309256862222139331413262958046621) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (73518132079 : Int) * (24930648152358820630428963232623134252761895622607194087136114641891638598451890001265585345083985025060778735585042294608145717441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1832854683680193090508546565363022385625498012921247633233660711093475272886720494040222780557131204420076456085335756751802886404105651889839 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanP6) = N3.frac (1832854683680193090508546565363022385625498012921247633233660711093475272886720494040222780557131204420076456085335756751802886404105651889839) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1832854683680193090508546565363022385625498012921247633233660711093475272886720494040222780557131204420076456085335756751802886404105651889839 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1832854683680193090508546565363022385625498012921247633233660711093475272886720494040222780557131204420076456085335756751802886404105651889839 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanP6) / (13 : Rat)) = N3.frac (1832854683680193090508546565363022385625498012921247633233660711093475272886720494040222780557131204420076456085335756751802886404105651889839) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((93832212870447069513257551219855483932716701600296078955311787456409206355019941053280125724226094735309256862222139331413262958046621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1832854683680193090508546565363022385625498012921247633233660711093475272886720494040222780557131204420076456085335756751802886404105651889839 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1474670403058573632280396597689111024653977805935626091323930061876061853991274247967312006022829048688041906613735851549827101280354126859108105085675914736543 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanH0) - ((q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanP6) / (13 : Rat))) = N3.frac (1474670403058573632280396597689111024653977805935626091323930061876061853991274247967312006022829048688041906613735851549827101280354126859108105085675914736543) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((93832212870447069513257551219855483932716701600296078955311787456409206355019941053280125724226094735309256862222139331413262958046621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1832854683680193090508546565363022385625498012921247633233660711093475272886720494040222780557131204420076456085335756751802886404105651889839 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1474670403058575446806533441080270628115077515327787860566962853911218755315378230507832163876118148508594658173628227425518625762753311143965645150271285677153 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanH0) + ((q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanP6) / (13 : Rat))) = N3.frac (1474670403058575446806533441080270628115077515327787860566962853911218755315378230507832163876118148508594658173628227425518625762753311143965645150271285677153) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4594883255 : Int) * 1099511627776 - (73518132079 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G020082P04AtanUp - q11EdgeS004G020082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1474670403058575446806533441080270628115077515327787860566962853911218755315378230507832163876118148508594658173628227425518625762753311143965645150271285677153 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1474670403078663898727816851089211206288796540505280089615011943266997430350567497647137355641592318281808229008041713727284877381085518867461865266217262959713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanH0) + ((q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P04AtanUp - q11EdgeS004G020082P04AtanDown)) = N3.frac (1474670403078663898727816851089211206288796540505280089615011943266997430350567497647137355641592318281808229008041713727284877381085518867461865266217262959713) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G020082P04AtanSeries.lo = N3.frac (1474670403058573632280396597689111024653977805935626091323930061876061853991274247967312006022829048688041906613735851549827101280354126859108105085675914736543) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cbae7acbba0110f
  have hBridge52 : q11EdgeS004G020082P04AtanSeries.hi = N3.frac (1474670403078663898727816851089211206288796540505280089615011943266997430350567497647137355641592318281808229008041713727284877381085518867461865266217262959713) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af5435e685937aee
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1474670403058573632280396597689111024653977805935626091323930061876061853991274247967312006022829048688041906613735851549827101280354126859108105085675914736543 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1474670403058573632280396597689111024653977805935626091323930061876061853991274247967312006022829048688041906613735851549827101280354126859108105085675914736543 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanH0) - ((q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanP6) / (13 : Rat))) = q11EdgeS004G020082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1474670403078663898727816851089211206288796540505280089615011943266997430350567497647137355641592318281808229008041713727284877381085518867461865266217262959713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1474670403078663898727816851089211206288796540505280089615011943266997430350567497647137355641592318281808229008041713727284877381085518867461865266217262959713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanH0) + ((q11EdgeS004G020082P04AtanDown * q11EdgeS004G020082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P04AtanUp - q11EdgeS004G020082P04AtanDown)) = q11EdgeS004G020082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dd8be4d730e8a371 : q11EdgeS004G020082P04AtanShifted.lo = N3.frac (1117275304259624548029037617038323084132470688360946656014968079905650265941709008389323339020273268102322398599548461246197630233394941592543909693993975461677106597033134959) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97f6a4e2f2204d7d : q11EdgeS004G020082P04AtanShifted.hi = N3.frac (223455060852308101028642067396303884145081879531447952055800590191280708200739948037494391063243214639245582053705889991856126597952972877932003530308240979417272457255035933) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P04AtanShifted_exact : atanS q11EdgeS004G020082P04AtanReduced = q11EdgeS004G020082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G020082P04AtanReduced q11EdgeS004G020082P04AtanRatio q11EdgeS004G020082P04AtanIndex q11EdgeS004G020082P04AtanSeries q11EdgeS004G020082P04AtanShifted
    q11EdgeS004G020082P04AtanIndex_exact q11EdgeS004G020082P04AtanRatio_exact q11EdgeS004G020082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G020082P04AtanSeries.lo = N3.frac (1474670403058573632280396597689111024653977805935626091323930061876061853991274247967312006022829048688041906613735851549827101280354126859108105085675914736543) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cbae7acbba0110f
  have hBridge9 : q11EdgeS004G020082P04AtanSeries.hi = N3.frac (1474670403078663898727816851089211206288796540505280089615011943266997430350567497647137355641592318281808229008041713727284877381085518867461865266217262959713) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af5435e685937aee
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1474670403058573632280396597689111024653977805935626091323930061876061853991274247967312006022829048688041906613735851549827101280354126859108105085675914736543 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1117275304259624548029037617038323084132470688360946656014968079905650265941709008389323339020273268102322398599548461246197630233394941592543909693993975461677106597033134959 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G020082P04AtanSeries.lo) = N3.frac (1117275304259624548029037617038323084132470688360946656014968079905650265941709008389323339020273268102322398599548461246197630233394941592543909693993975461677106597033134959) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1474670403078663898727816851089211206288796540505280089615011943266997430350567497647137355641592318281808229008041713727284877381085518867461865266217262959713 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (223455060852308101028642067396303884145081879531447952055800590191280708200739948037494391063243214639245582053705889991856126597952972877932003530308240979417272457255035933 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G020082P04AtanSeries.hi) = N3.frac (223455060852308101028642067396303884145081879531447952055800590191280708200739948037494391063243214639245582053705889991856126597952972877932003530308240979417272457255035933) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G020082P04AtanShifted.lo = N3.frac (1117275304259624548029037617038323084132470688360946656014968079905650265941709008389323339020273268102322398599548461246197630233394941592543909693993975461677106597033134959) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd8be4d730e8a371
  have hBridge21 : q11EdgeS004G020082P04AtanShifted.hi = N3.frac (223455060852308101028642067396303884145081879531447952055800590191280708200739948037494391063243214639245582053705889991856126597952972877932003530308240979417272457255035933) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97f6a4e2f2204d7d
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1117275304259624548029037617038323084132470688360946656014968079905650265941709008389323339020273268102322398599548461246197630233394941592543909693993975461677106597033134959 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1117275304259624548029037617038323084132470688360946656014968079905650265941709008389323339020273268102322398599548461246197630233394941592543909693993975461677106597033134959 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G020082P04AtanSeries.lo) = q11EdgeS004G020082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (223455060852308101028642067396303884145081879531447952055800590191280708200739948037494391063243214639245582053705889991856126597952972877932003530308240979417272457255035933 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (223455060852308101028642067396303884145081879531447952055800590191280708200739948037494391063243214639245582053705889991856126597952972877932003530308240979417272457255035933 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G020082P04AtanSeries.hi) = q11EdgeS004G020082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G020082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_98bb04b3269ae458 : q11EdgeS004G020082P04AtanPositive.lo = N3.frac (438298452817991811256299893399850357481473343723749949598136047713651210490251527751322921728182138260373755831947055562721850986610801276556675669080757424682296677949135843) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab318ab8d455f5d4 : q11EdgeS004G020082P04AtanPositive.hi = N3.frac (2191492264091875013406204321223353960467072865764585652526972155402152888473410860531612535426785536776111212350774863152325235595604353708371642825887402810969823616506541201) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P04AtanPositive_exact : atanP q11EdgeS004G020082P04AtanMagnitude = q11EdgeS004G020082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G020082P04AtanMagnitude q11EdgeS004G020082P04AtanReduced q11EdgeS004G020082P04AtanShifted q11EdgeS004G020082P04AtanPositive
    q11EdgeS004G020082P04AtanReduced_exact q11EdgeS004G020082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P04AtanMagnitude = N3.frac (7599954099180201429539) (4457155457550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt7 : (1 : Int) * 4457155457550000000000 < (7599954099180201429539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3142798641630201429538 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G020082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G020082P04AtanShifted.lo = N3.frac (1117275304259624548029037617038323084132470688360946656014968079905650265941709008389323339020273268102322398599548461246197630233394941592543909693993975461677106597033134959) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd8be4d730e8a371
  have hBridge24 : q11EdgeS004G020082P04AtanShifted.hi = N3.frac (223455060852308101028642067396303884145081879531447952055800590191280708200739948037494391063243214639245582053705889991856126597952972877932003530308240979417272457255035933) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97f6a4e2f2204d7d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) - (223455060852308101028642067396303884145081879531447952055800590191280708200739948037494391063243214639245582053705889991856126597952972877932003530308240979417272457255035933 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (438298452817991811256299893399850357481473343723749949598136047713651210490251527751322921728182138260373755831947055562721850986610801276556675669080757424682296677949135843 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P04AtanShifted.hi) = N3.frac (438298452817991811256299893399850357481473343723749949598136047713651210490251527751322921728182138260373755831947055562721850986610801276556675669080757424682296677949135843) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (1117275304259624548029037617038323084132470688360946656014968079905650265941709008389323339020273268102322398599548461246197630233394941592543909693993975461677106597033134959 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2191492264091875013406204321223353960467072865764585652526972155402152888473410860531612535426785536776111212350774863152325235595604353708371642825887402810969823616506541201 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P04AtanShifted.lo) = N3.frac (2191492264091875013406204321223353960467072865764585652526972155402152888473410860531612535426785536776111212350774863152325235595604353708371642825887402810969823616506541201) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G020082P04AtanPositive.lo = N3.frac (438298452817991811256299893399850357481473343723749949598136047713651210490251527751322921728182138260373755831947055562721850986610801276556675669080757424682296677949135843) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98bb04b3269ae458
  have hBridge46 : q11EdgeS004G020082P04AtanPositive.hi = N3.frac (2191492264091875013406204321223353960467072865764585652526972155402152888473410860531612535426785536776111212350774863152325235595604353708371642825887402810969823616506541201) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab318ab8d455f5d4
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (438298452817991811256299893399850357481473343723749949598136047713651210490251527751322921728182138260373755831947055562721850986610801276556675669080757424682296677949135843 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (438298452817991811256299893399850357481473343723749949598136047713651210490251527751322921728182138260373755831947055562721850986610801276556675669080757424682296677949135843 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P04AtanShifted.hi) = q11EdgeS004G020082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2191492264091875013406204321223353960467072865764585652526972155402152888473410860531612535426785536776111212350774863152325235595604353708371642825887402810969823616506541201 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2191492264091875013406204321223353960467072865764585652526972155402152888473410860531612535426785536776111212350774863152325235595604353708371642825887402810969823616506541201 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P04AtanShifted.lo) = q11EdgeS004G020082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G020082P04AtanValue_exact : atanI q11EdgeS004G020082P04AtanArgument = q11EdgeS004G020082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G020082P04AtanArgument q11EdgeS004G020082P04AtanMagnitude q11EdgeS004G020082P04AtanPositive q11EdgeS004G020082P04AtanValue
    q11EdgeS004G020082P04AtanMagnitude_exact q11EdgeS004G020082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P04AtanArgument = N3.frac (7599954099180201429539) (4457155457550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt7 : (0 : Int) * 4457155457550000000000 ≤ (7599954099180201429539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7599954099180201429539 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G020082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P04AtanPositive.lo = N3.frac (438298452817991811256299893399850357481473343723749949598136047713651210490251527751322921728182138260373755831947055562721850986610801276556675669080757424682296677949135843) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98bb04b3269ae458
  have hBridge10 : q11EdgeS004G020082P04AtanPositive.hi = N3.frac (2191492264091875013406204321223353960467072865764585652526972155402152888473410860531612535426785536776111212350774863152325235595604353708371642825887402810969823616506541201) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab318ab8d455f5d4
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1143914026483 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (438298452817991811256299893399850357481473343723749949598136047713651210490251527751322921728182138260373755831947055562721850986610801276556675669080757424682296677949135843 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 387263562849893341926369386045220713964785666474944182706876915232874477409717068900575088386368184589758827663368271157172086363089000610031223821108690422011596069475975168 rfl
  have hInt13 : (438298452817991811256299893399850357481473343723749949598136047713651210490251527751322921728182138260373755831947055562721850986610801276556675669080757424682296677949135843 : Int) * 1099511627776 < ((1143914026483 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34021808386340116744328127936491296925496164850798255699622683841097942187564546312901772495975680435560288583848709981714174554366449475932157679644000777988403930524024831 rfl
  have hBridge14 : (rdn q11EdgeS004G020082P04AtanPositive.lo) = N3.frac (1143914026483) 1099511627776 := root129_rdn_cert (1143914026483 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1143914026485 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2191492264091875013406204321223353960467072865764585652526972155402152888473410860531612535426785536776111212350774863152325235595604353708371642825887402810969823616506541201 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1936508095001558307789729153333903799923931032629676666651012968768351959372875767798014289116885996153063010504428662116300478739888688319682479927060089800714298463119998975 rfl
  have hInt17 : (2191492264091875013406204321223353960467072865764585652526972155402152888473410860531612535426785536776111212350774863152325235595604353708371642825887402810969823616506541201 : Int) * 1099511627776 ≤ (1143914026485 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 169918761179608985563758416574656254527478123999035525381485026601510138613532308269370015294833328973532570731656243578130825847388562110134427576703366199285701536880001024 rfl
  have hBridge18 : (rup q11EdgeS004G020082P04AtanPositive.hi) = N3.frac (1143914026485) 1099511627776 := root129_rup_cert (1143914026485 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G020082P04AtanValue.lo = N3.frac (1143914026483) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G020082P04AtanValue.hi = N3.frac (1143914026485) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1143914026483 : Int) * 1099511627776 = (1143914026483 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G020082P04AtanPositive.lo) = q11EdgeS004G020082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1143914026485 : Int) * 1099511627776 = (1143914026485 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G020082P04AtanPositive.hi) = q11EdgeS004G020082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G020082P04 : EV := ⟨⟨((51626966165 : Rat) / 1099511627776), ((6453370771 : Rat) / 137438953472)⟩, ⟨((467750956029 : Rat) / 1099511627776), ((233875478015 : Rat) / 549755813888)⟩, ⟨((1143914026483 : Rat) / 1099511627776), ((1143914026485 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G020082P04AtU_exact : edge q11EdgeS004G020082P04U q11EdgeS004G020082Y = q11EdgeS004G020082P04 := by
  refine q11Edge082_exact q11EdgeS004G020082P04U q11EdgeS004G020082Y q11EdgeS004G020082P04LogArgument q11EdgeS004G020082P04AtanArgument q11EdgeS004G020082P04LogValue q11EdgeS004G020082P04AtanValue q11EdgeS004G020082P04
    q11EdgeS004G020082P04LogArgument_exact q11EdgeS004G020082P04AtanArgument_exact q11EdgeS004G020082P04LogValue_exact q11EdgeS004G020082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P04U = N3.frac (7599954099180201429539) (5757660409708729805000) := rfl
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
  have hInt18 : (0 : Int) * 5757660409708729805000 ≤ (7599954099180201429539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7599954099180201429539 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G020082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1151532081941745961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151532081941745960 rfl
  have hInt22 : (0 : Int) * 1151532081941745961 ≤ (891431091510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891431091510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G020082P04LogValue.lo = N3.frac (467750956029) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G020082P04LogValue.hi = N3.frac (233875478015) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (467750956029 : Int) * (1099511627776 : Int) = (467750956029 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P04LogValue.lo) = N3.frac (467750956029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (233875478015 : Int) * (549755813888 : Int) = (233875478015 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P04LogValue.hi) = N3.frac (233875478015) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G020082P04AtanValue.lo = N3.frac (1143914026483) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G020082P04AtanValue.hi = N3.frac (1143914026485) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((467750956029 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631760671747 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P04LogValue.lo) - (1 : Rat)) = N3.frac (-631760671747) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7599954099180201429539 : Int) * (-631760671747 : Int) * (6330614569260276581932917063680000 : Int) = (-4801352106944450317128328328534633 : Int) * 5757660409708729805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4801352106944450317128328328534633) (6330614569260276581932917063680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (891431091510000000 : Int) * (1143914026483 : Int) * (9891585264469182159270182912 : Int) = (7966566634541716691088515625 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G020082Y * q11EdgeS004G020082P04AtanValue.lo) = N3.frac (7966566634541716691088515625) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4801352106944450317128328328534633 : Int) * 9891585264469182159270182912 + (7966566634541716691088515625 : Int) * 6330614569260276581932917063680000) * (6330614569260276581932917063680000 : Int) = (297250539162248365168321671465367 : Int) * 6330614569260276581932917063680000 * 9891585264469182159270182912 := rfl
  have hBridge57 : ((q11EdgeS004G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P04AtanValue.lo)) = N3.frac (297250539162248365168321671465367) (6330614569260276581932917063680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((233875478015 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-315880335873 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P04LogValue.hi) - (1 : Rat)) = N3.frac (-315880335873) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3165307284630138290966458531840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7599954099180201429539 : Int) * (-315880335873 : Int) * (3165307284630138290966458531840000 : Int) = (-2400676053468425181514574063552547 : Int) * 5757660409708729805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2400676053468425181514574063552547) (3165307284630138290966458531840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (891431091510000000 : Int) * (1143914026485 : Int) * (9891585264469182159270182912 : Int) = (7966566634555645301893359375 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G020082Y * q11EdgeS004G020082P04AtanValue.hi) = N3.frac (7966566634555645301893359375) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3165307284630138290966458531840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3165307284630138290966458531840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2400676053468425181514574063552547 : Int) * 9891585264469182159270182912 + (7966566634555645301893359375 : Int) * 3165307284630138290966458531840000) * (3165307284630138290966458531840000 : Int) = (148625269589381315091300936447453 : Int) * 3165307284630138290966458531840000 * 9891585264469182159270182912 := rfl
  have hBridge77 : ((q11EdgeS004G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P04AtanValue.hi)) = N3.frac (148625269589381315091300936447453) (3165307284630138290966458531840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6330614569260276581932917063680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (51626966165 : Int) * 6330614569260276581932917063680000 ≤ (297250539162248365168321671465367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 720987180223661676504250992033792 rfl
  have hInt80 : (297250539162248365168321671465367 : Int) * 1099511627776 < ((51626966165 : Int)+1) * 6330614569260276581932917063680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5609627389036614905428666071646207 rfl
  have hBridge81 : (rdn ((q11EdgeS004G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P04AtanValue.lo))) = N3.frac (51626966165) 1099511627776 := root129_rdn_cert (51626966165 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3165307284630138290966458531840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((51626966168 : Int)-1) * 3165307284630138290966458531840000 < (148625269589381315091300936447453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3108692224539290335700002461974527 rfl
  have hInt84 : (148625269589381315091300936447453 : Int) * 1099511627776 ≤ (51626966168 : Int) * 3165307284630138290966458531840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56615060090847955266456069865472 rfl
  have hBridge85 : (rup ((q11EdgeS004G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P04AtanValue.hi))) = N3.frac (51626966168) 1099511627776 := root129_rup_cert (51626966168 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G020082P04.g.lo = N3.frac (51626966165) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (51626966165 : Int) * 1099511627776 = (51626966165 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P04AtanValue.lo))) = q11EdgeS004G020082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G020082P04.g.hi = N3.frac (6453370771) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (51626966168 : Int) * 137438953472 = (6453370771 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P04AtanValue.hi))) = q11EdgeS004G020082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G020082P04.l.lo = N3.frac (467750956029) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (467750956029 : Int) * 1099511627776 = (467750956029 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P04LogValue.lo) = q11EdgeS004G020082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G020082P04.l.hi = N3.frac (233875478015) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (233875478015 : Int) * 549755813888 = (233875478015 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P04LogValue.hi) = q11EdgeS004G020082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G020082P04.a.lo = N3.frac (1143914026483) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1143914026483 : Int) * 1099511627776 = (1143914026483 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G020082P04AtanValue.lo = q11EdgeS004G020082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G020082P04.a.hi = N3.frac (1143914026485) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1143914026485 : Int) * 1099511627776 = (1143914026485 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G020082P04AtanValue.hi = q11EdgeS004G020082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G020082P04_exact : edge (q11EdgeS004G020082X - pinnedEdge 4) q11EdgeS004G020082Y = q11EdgeS004G020082P04 := by
  rw [q11EdgeS004G020082P04U_exact]
  exact q11EdgeS004G020082P04AtU_exact

end Li2Lean.P0.Q11Data
end
