/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G034.Coordinates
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
def q11EdgeS000G034082P02U : Rat := ((2382430652041418409821 : Rat) / 1250875650505354645000)
def q11EdgeS000G034082P02LogArgument : Rat := ((5681715810305410949536636951256100309252041 : Rat) / 1564689893027194140345171817223076025000000)
def q11EdgeS000G034082P02AtanArgument : Rat := ((2382430652041418409821 : Rat) / 75762777925000000000)
theorem q11EdgeS000G034082P02U_exact : q11EdgeS000G034082X - pinnedEdge 2 = q11EdgeS000G034082P02U := by
  have hBridge1 : q11EdgeS000G034082X = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007868477294095732321 : Int) * 32 - (16 : Int) * 1250875650505354645000) * (1250875650505354645000 : Int) = (2382430652041418409821 : Int) * 1250875650505354645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G034082X - pinnedEdge 2) = N3.frac (2382430652041418409821) (1250875650505354645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G034082P02U = N3.frac (2382430652041418409821) (1250875650505354645000) := rfl
  have hInt9 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2382430652041418409821 : Int) * 1250875650505354645000 = (2382430652041418409821 : Int) * 1250875650505354645000 := rfl
  have hBridge12 : (q11EdgeS000G034082X - pinnedEdge 2) = q11EdgeS000G034082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G034082P02LogArgument_exact : q11EdgeS000G034082P02U ^ 2 + q11EdgeS000G034082Y ^ 2 = q11EdgeS000G034082P02LogArgument := by
  have hBridge1 : q11EdgeS000G034082P02U = N3.frac (2382430652041418409821) (1250875650505354645000) := rfl
  have hInt2 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382430652041418409821 : Int) * (2382430652041418409821 : Int) * (1564689893027194140345171817223076025000000 : Int) = (5675975811786498082231011951256100309252041 : Int) * 1250875650505354645000 * 1250875650505354645000 := rfl
  have hBridge6 : (q11EdgeS000G034082P02U * q11EdgeS000G034082P02U) = N3.frac (5675975811786498082231011951256100309252041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P02U ^ 2) = (q11EdgeS000G034082P02U * q11EdgeS000G034082P02U) := pow_two q11EdgeS000G034082P02U
  have hBridge8 : (q11EdgeS000G034082P02U ^ 2) = N3.frac (5675975811786498082231011951256100309252041) (1564689893027194140345171817223076025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt10 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62587595721087765613806872688923041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15152555585000000 : Int) * (15152555585000000 : Int) * (62587595721087765613806872688923041 : Int) = (229599940756514692225000000000000 : Int) * 250175130101070929 * 250175130101070929 := rfl
  have hBridge14 : (q11EdgeS000G034082Y * q11EdgeS000G034082Y) = N3.frac (229599940756514692225000000000000) (62587595721087765613806872688923041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G034082Y ^ 2) = (q11EdgeS000G034082Y * q11EdgeS000G034082Y) := pow_two q11EdgeS000G034082Y
  have hBridge16 : (q11EdgeS000G034082Y ^ 2) = N3.frac (229599940756514692225000000000000) (62587595721087765613806872688923041) := hBridge15.trans hBridge14
  have hInt17 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62587595721087765613806872688923041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5675975811786498082231011951256100309252041 : Int) * 62587595721087765613806872688923041 + (229599940756514692225000000000000 : Int) * 1564689893027194140345171817223076025000000) * (1564689893027194140345171817223076025000000 : Int) = (5681715810305410949536636951256100309252041 : Int) * 1564689893027194140345171817223076025000000 * 62587595721087765613806872688923041 := rfl
  have hBridge21 : ((q11EdgeS000G034082P02U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = N3.frac (5681715810305410949536636951256100309252041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G034082P02LogArgument = N3.frac (5681715810305410949536636951256100309252041) (1564689893027194140345171817223076025000000) := rfl
  have hInt23 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5681715810305410949536636951256100309252041 : Int) * 1564689893027194140345171817223076025000000 = (5681715810305410949536636951256100309252041 : Int) * 1564689893027194140345171817223076025000000 := rfl
  have hBridge26 : ((q11EdgeS000G034082P02U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = q11EdgeS000G034082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G034082P02AtanArgument_exact : q11EdgeS000G034082P02U / q11EdgeS000G034082Y = q11EdgeS000G034082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G034082P02U = N3.frac (2382430652041418409821) (1250875650505354645000) := rfl
  have hBridge2 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15152555585000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2382430652041418409821 : Int) * 250175130101070929 * (75762777925000000000 : Int) = (2382430652041418409821 : Int) * 1250875650505354645000 * (15152555585000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G034082P02U / q11EdgeS000G034082Y) = N3.frac (2382430652041418409821) (75762777925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G034082P02AtanArgument = N3.frac (2382430652041418409821) (75762777925000000000) := rfl
  have hInt10 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2382430652041418409821 : Int) * 75762777925000000000 = (2382430652041418409821 : Int) * 75762777925000000000 := rfl
  have hBridge13 : (q11EdgeS000G034082P02U / q11EdgeS000G034082Y) = q11EdgeS000G034082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G034082P02LogK : Int := 2
def q11EdgeS000G034082P02LogDown : Rat := ((998139092447 : Rat) / 1099511627776)
def q11EdgeS000G034082P02LogUp : Rat := ((31191846639 : Rat) / 34359738368)
def q11EdgeS000G034082P02LogY : Rat := ((-101372535329 : Rat) / 2097650720223)
theorem q11EdgeS000G034082P02LogK_exact : logRed q11EdgeS000G034082P02LogArgument = q11EdgeS000G034082P02LogK := by
  have hBridge1 : q11EdgeS000G034082P02LogArgument = N3.frac (5681715810305410949536636951256100309252041) (1564689893027194140345171817223076025000000) := rfl
  have hInt2 : (1564689893027194140345171817223076025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-465681621818445095566815798879105611594439 : Int) * 5681715810305410949536636951256100309252041 + (1690987233346013420727557118782442953046301 : Int) * 1564689893027194140345171817223076025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G034082P02LogArgument.num = (5681715810305410949536636951256100309252041 : Int) ∧ q11EdgeS000G034082P02LogArgument.den = (1564689893027194140345171817223076025000000 : Nat) := N3.canonical hInt2 (-465681621818445095566815798879105611594439) (1690987233346013420727557118782442953046301) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5681715810305410949536636951256100309252041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5681715810305410949536636951256100309252041 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5681715810305410949536636951256100309252041 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564689893027194140345171817223076025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564689893027194140345171817223076025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564689893027194140345171817223076025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6258759572108776561380687268892304100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5681715810305410949536636951256100309252041 : Int) * 1 * (6258759572108776561380687268892304100000000 : Int) = (5681715810305410949536636951256100309252041 : Int) * 1564689893027194140345171817223076025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G034082P02LogArgument / pow2z (2 : Int)) = N3.frac (5681715810305410949536636951256100309252041) (6258759572108776561380687268892304100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6258759572108776561380687268892304100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6258759572108776561380687268892304099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5681715810305410949536636951256100309252041 : Int) * 3 ≤ (4 : Int) * 6258759572108776561380687268892304100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7989890857518873396912838221800915472243877 rfl
  have hBridge42 : (q11EdgeS000G034082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6258759572108776561380687268892304100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6258759572108776561380687268892304099999999 rfl
  have hInt45 : (2 : Int) * 6258759572108776561380687268892304100000000 ≤ (5681715810305410949536636951256100309252041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4527628286698679725848536315983692727756123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G034082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G034082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G034082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5681715810305410949536636951256100309252041 : Int) - (Nat.log2 1564689893027194140345171817223076025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G034082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G034082P02LogDown_exact : rdn (q11EdgeS000G034082P02LogArgument / pow2z q11EdgeS000G034082P02LogK) = q11EdgeS000G034082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G034082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P02LogArgument = N3.frac (5681715810305410949536636951256100309252041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6258759572108776561380687268892304100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5681715810305410949536636951256100309252041 : Int) * 1 * (6258759572108776561380687268892304100000000 : Int) = (5681715810305410949536636951256100309252041 : Int) * 1564689893027194140345171817223076025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P02LogArgument / pow2z q11EdgeS000G034082P02LogK) = N3.frac (5681715810305410949536636951256100309252041) (6258759572108776561380687268892304100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6258759572108776561380687268892304100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998139092447 : Int) * 6258759572108776561380687268892304100000000 ≤ (5681715810305410949536636951256100309252041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908937885616907379053349518911460260290816 rfl
  have hInt18 : (5681715810305410949536636951256100309252041 : Int) * 1099511627776 < ((998139092447 : Int)+1) * 6258759572108776561380687268892304100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5349821686491869182327337749980843839709183 rfl
  have hBridge19 : (rdn (q11EdgeS000G034082P02LogArgument / pow2z q11EdgeS000G034082P02LogK)) = N3.frac (998139092447) 1099511627776 := root129_rdn_cert (998139092447 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P02LogDown = N3.frac (998139092447) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998139092447 : Int) * 1099511627776 = (998139092447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G034082P02LogArgument / pow2z q11EdgeS000G034082P02LogK)) = q11EdgeS000G034082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P02LogUp_exact : rup (q11EdgeS000G034082P02LogArgument / pow2z q11EdgeS000G034082P02LogK) = q11EdgeS000G034082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G034082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P02LogArgument = N3.frac (5681715810305410949536636951256100309252041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6258759572108776561380687268892304100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5681715810305410949536636951256100309252041 : Int) * 1 * (6258759572108776561380687268892304100000000 : Int) = (5681715810305410949536636951256100309252041 : Int) * 1564689893027194140345171817223076025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P02LogArgument / pow2z q11EdgeS000G034082P02LogK) = N3.frac (5681715810305410949536636951256100309252041) (6258759572108776561380687268892304100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6258759572108776561380687268892304100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998139092448 : Int)-1) * 6258759572108776561380687268892304100000000 < (5681715810305410949536636951256100309252041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 908937885616907379053349518911460260290815 rfl
  have hInt18 : (5681715810305410949536636951256100309252041 : Int) * 1099511627776 ≤ (998139092448 : Int) * 6258759572108776561380687268892304100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5349821686491869182327337749980843839709184 rfl
  have hBridge19 : (rup (q11EdgeS000G034082P02LogArgument / pow2z q11EdgeS000G034082P02LogK)) = N3.frac (998139092448) 1099511627776 := root129_rup_cert (998139092448 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P02LogUp = N3.frac (31191846639) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998139092448 : Int) * 34359738368 = (31191846639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G034082P02LogArgument / pow2z q11EdgeS000G034082P02LogK)) = q11EdgeS000G034082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P02LogY_exact : logCoordinate q11EdgeS000G034082P02LogDown = q11EdgeS000G034082P02LogY := by
  have hBridge1 : q11EdgeS000G034082P02LogDown = N3.frac (998139092447) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998139092447 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-101372535329 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G034082P02LogDown - (1 : Rat)) = N3.frac (-101372535329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998139092447 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2097650720223 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G034082P02LogDown + (1 : Rat)) = N3.frac (2097650720223) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-101372535329 : Int) * 1099511627776 * (2097650720223 : Int) = (-101372535329 : Int) * 1099511627776 * (2097650720223 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G034082P02LogDown - (1 : Rat)) / (q11EdgeS000G034082P02LogDown + (1 : Rat))) = N3.frac (-101372535329) (2097650720223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G034082P02LogDown = ((q11EdgeS000G034082P02LogDown - (1 : Rat)) / (q11EdgeS000G034082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G034082P02LogDown = N3.frac (-101372535329) (2097650720223) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G034082P02LogY = N3.frac (-101372535329) (2097650720223) := rfl
  have hInt23 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-101372535329 : Int) * 2097650720223 = (-101372535329 : Int) * 2097650720223 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G034082P02LogDown = q11EdgeS000G034082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G034082P02LogH0 : Rat := ((635522485774940763998726321716327295009861885420022358943557678259933331574869831744278533945226046938705818002025502060527628 : Rat) / 635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865)
def q11EdgeS000G034082P02LogH1 : Rat := ((48174147445166691367911760919977979960252387428485470659731748887821170113054321127894648484705442443 : Rat) / 144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185)
def q11EdgeS000G034082P02LogH2 : Rat := ((6570750516493553776099330690283190620771163742997193508941494641485038431328 : Rat) / 32798938053386781646278763556543818471791076889165417260220610733642432883265)
def q11EdgeS000G034082P02LogH3 : Rat := ((213361011712717869743735929892077548611573229732535 : Rat) / 1490813878927656038943926602514277814101701396874957)
def q11EdgeS000G034082P02LogH4 : Rat := ((5388223500316004556790132 : Rat) / 48401523984572776832867019)
def q11EdgeS000G034082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P02LogP1 : Rat := ((10276390919029353138241 : Rat) / 4400138544052070621169729)
def q11EdgeS000G034082P02LogP2 : Rat := ((105604210320708953207528789673682595256574081 : Rat) / 19361219206852675830440605227458153429892225933441)
def q11EdgeS000G034082P02LogP3 : Rat := ((1085230147950999379368220185482319788108289379537292308863650531521 : Rat) / 85192046891913718561763022224789138887769030880949135740832755152318007489)
def q11EdgeS000G034082P02LogP4 : Rat := ((11152249237460531389670320438959707275916618362502887550690551789068828461470649040994561 : Rat) / 374856809175800957766364346816071173252492851003923185973547549013260128175707506954682663762100481)
def q11EdgeS000G034082P02LogP5 : Rat := ((114604872790591432907287797176407942412387316431512197765978324893323209929102826384406028692255866425162107201 : Rat) / 1649421894554813693243382434580667333287295090779012342532293847667961045966563649876567565404837177456977766147746253539649)
def q11EdgeS000G034082P02LogP6 : Rat := ((1177724474021748002441764537597430315693023443485012606490080933434280771384566246632886535533916923722890470436581921532505814573441 : Rat) / 7257684853634025874999619819618333211288734634316336707226710578763012151336246286989329661814023356781603695120386331290507301573779795419060085121)
theorem q11EdgeS000G034082P02LogH6_exact : hsum (q11EdgeS000G034082P02LogY ^ 2) 6 0 = q11EdgeS000G034082P02LogH6 := by
  have hBridge1 : q11EdgeS000G034082P02LogY = N3.frac (-101372535329) (2097650720223) := rfl
  have hInt2 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101372535329 : Int) * (-101372535329 : Int) * (4400138544052070621169729 : Int) = (10276390919029353138241 : Int) * 2097650720223 * 2097650720223 := rfl
  have hBridge6 : (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) = N3.frac (10276390919029353138241) (4400138544052070621169729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P02LogY ^ 2) = (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) := pow_two q11EdgeS000G034082P02LogY
  have hBridge8 : (q11EdgeS000G034082P02LogY ^ 2) = N3.frac (10276390919029353138241) (4400138544052070621169729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G034082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G034082P02LogH5_exact : hsum (q11EdgeS000G034082P02LogY ^ 2) 5 1 = q11EdgeS000G034082P02LogH5 := by
  have hBridge1 : q11EdgeS000G034082P02LogY = N3.frac (-101372535329) (2097650720223) := rfl
  have hInt2 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101372535329 : Int) * (-101372535329 : Int) * (4400138544052070621169729 : Int) = (10276390919029353138241 : Int) * 2097650720223 * 2097650720223 := rfl
  have hBridge6 : (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) = N3.frac (10276390919029353138241) (4400138544052070621169729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P02LogY ^ 2) = (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) := pow_two q11EdgeS000G034082P02LogY
  have hBridge8 : (q11EdgeS000G034082P02LogY ^ 2) = N3.frac (10276390919029353138241) (4400138544052070621169729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10276390919029353138241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4400138544052070621169729 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH6)) = q11EdgeS000G034082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P02LogY ^ 2) 5 0 q11EdgeS000G034082P02LogH6 q11EdgeS000G034082P02LogH5 q11EdgeS000G034082P02LogH6_exact hBridge32
theorem q11EdgeS000G034082P02LogH4_exact : hsum (q11EdgeS000G034082P02LogY ^ 2) 4 2 = q11EdgeS000G034082P02LogH4 := by
  have hBridge1 : q11EdgeS000G034082P02LogY = N3.frac (-101372535329) (2097650720223) := rfl
  have hInt2 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101372535329 : Int) * (-101372535329 : Int) * (4400138544052070621169729 : Int) = (10276390919029353138241 : Int) * 2097650720223 * 2097650720223 := rfl
  have hBridge6 : (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) = N3.frac (10276390919029353138241) (4400138544052070621169729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P02LogY ^ 2) = (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) := pow_two q11EdgeS000G034082P02LogY
  have hBridge8 : (q11EdgeS000G034082P02LogY ^ 2) = N3.frac (10276390919029353138241) (4400138544052070621169729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P02LogH4 = N3.frac (5388223500316004556790132) (48401523984572776832867019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48401523984572776832867019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10276390919029353138241 : Int) * (1 : Int) * (48401523984572776832867019 : Int) = (10276390919029353138241 : Int) * 4400138544052070621169729 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH5) = N3.frac (10276390919029353138241) (48401523984572776832867019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48401523984572776832867019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48401523984572776832867019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48401523984572776832867019 + (10276390919029353138241 : Int) * 9) * (48401523984572776832867019 : Int) = (5388223500316004556790132 : Int) * 9 * 48401523984572776832867019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH5)) = N3.frac (5388223500316004556790132) (48401523984572776832867019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48401523984572776832867019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48401523984572776832867019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5388223500316004556790132 : Int) * 48401523984572776832867019 = (5388223500316004556790132 : Int) * 48401523984572776832867019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH5)) = q11EdgeS000G034082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P02LogY ^ 2) 4 1 q11EdgeS000G034082P02LogH5 q11EdgeS000G034082P02LogH4 q11EdgeS000G034082P02LogH5_exact hBridge32
theorem q11EdgeS000G034082P02LogH3_exact : hsum (q11EdgeS000G034082P02LogY ^ 2) 3 3 = q11EdgeS000G034082P02LogH3 := by
  have hBridge1 : q11EdgeS000G034082P02LogY = N3.frac (-101372535329) (2097650720223) := rfl
  have hInt2 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101372535329 : Int) * (-101372535329 : Int) * (4400138544052070621169729 : Int) = (10276390919029353138241 : Int) * 2097650720223 * 2097650720223 := rfl
  have hBridge6 : (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) = N3.frac (10276390919029353138241) (4400138544052070621169729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P02LogY ^ 2) = (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) := pow_two q11EdgeS000G034082P02LogY
  have hBridge8 : (q11EdgeS000G034082P02LogY ^ 2) = N3.frac (10276390919029353138241) (4400138544052070621169729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P02LogH3 = N3.frac (213361011712717869743735929892077548611573229732535) (1490813878927656038943926602514277814101701396874957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P02LogH4 = N3.frac (5388223500316004556790132) (48401523984572776832867019) := rfl
  have hInt19 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48401523984572776832867019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212973411275379434134846657502039687728814485267851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10276390919029353138241 : Int) * (5388223500316004556790132 : Int) * (212973411275379434134846657502039687728814485267851 : Int) = (55371491048347944127038912862551554679820637812 : Int) * 4400138544052070621169729 * 48401523984572776832867019 := rfl
  have hBridge23 : ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH4) = N3.frac (55371491048347944127038912862551554679820637812) (212973411275379434134846657502039687728814485267851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212973411275379434134846657502039687728814485267851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1490813878927656038943926602514277814101701396874957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212973411275379434134846657502039687728814485267851 + (55371491048347944127038912862551554679820637812 : Int) * 7) * (1490813878927656038943926602514277814101701396874957 : Int) = (213361011712717869743735929892077548611573229732535 : Int) * 7 * 212973411275379434134846657502039687728814485267851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH4)) = N3.frac (213361011712717869743735929892077548611573229732535) (1490813878927656038943926602514277814101701396874957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1490813878927656038943926602514277814101701396874957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1490813878927656038943926602514277814101701396874957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213361011712717869743735929892077548611573229732535 : Int) * 1490813878927656038943926602514277814101701396874957 = (213361011712717869743735929892077548611573229732535 : Int) * 1490813878927656038943926602514277814101701396874957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH4)) = q11EdgeS000G034082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P02LogY ^ 2) 3 2 q11EdgeS000G034082P02LogH4 q11EdgeS000G034082P02LogH3 q11EdgeS000G034082P02LogH4_exact hBridge32
theorem q11EdgeS000G034082P02LogH2_exact : hsum (q11EdgeS000G034082P02LogY ^ 2) 2 4 = q11EdgeS000G034082P02LogH2 := by
  have hBridge1 : q11EdgeS000G034082P02LogY = N3.frac (-101372535329) (2097650720223) := rfl
  have hInt2 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101372535329 : Int) * (-101372535329 : Int) * (4400138544052070621169729 : Int) = (10276390919029353138241 : Int) * 2097650720223 * 2097650720223 := rfl
  have hBridge6 : (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) = N3.frac (10276390919029353138241) (4400138544052070621169729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P02LogY ^ 2) = (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) := pow_two q11EdgeS000G034082P02LogY
  have hBridge8 : (q11EdgeS000G034082P02LogY ^ 2) = N3.frac (10276390919029353138241) (4400138544052070621169729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P02LogH2 = N3.frac (6570750516493553776099330690283190620771163742997193508941494641485038431328) (32798938053386781646278763556543818471791076889165417260220610733642432883265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P02LogH3 = N3.frac (213361011712717869743735929892077548611573229732535) (1490813878927656038943926602514277814101701396874957) := rfl
  have hInt19 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1490813878927656038943926602514277814101701396874957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6559787610677356329255752711308763694358215377833083452044122146728486576653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10276390919029353138241 : Int) * (213361011712717869743735929892077548611573229732535 : Int) * (6559787610677356329255752711308763694358215377833083452044122146728486576653 : Int) = (2192581163239489368715595794885385282589673032822011379474498951310370935 : Int) * 4400138544052070621169729 * 1490813878927656038943926602514277814101701396874957 := rfl
  have hBridge23 : ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH3) = N3.frac (2192581163239489368715595794885385282589673032822011379474498951310370935) (6559787610677356329255752711308763694358215377833083452044122146728486576653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6559787610677356329255752711308763694358215377833083452044122146728486576653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32798938053386781646278763556543818471791076889165417260220610733642432883265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6559787610677356329255752711308763694358215377833083452044122146728486576653 + (2192581163239489368715595794885385282589673032822011379474498951310370935 : Int) * 5) * (32798938053386781646278763556543818471791076889165417260220610733642432883265 : Int) = (6570750516493553776099330690283190620771163742997193508941494641485038431328 : Int) * 5 * 6559787610677356329255752711308763694358215377833083452044122146728486576653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH3)) = N3.frac (6570750516493553776099330690283190620771163742997193508941494641485038431328) (32798938053386781646278763556543818471791076889165417260220610733642432883265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32798938053386781646278763556543818471791076889165417260220610733642432883265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32798938053386781646278763556543818471791076889165417260220610733642432883265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6570750516493553776099330690283190620771163742997193508941494641485038431328 : Int) * 32798938053386781646278763556543818471791076889165417260220610733642432883265 = (6570750516493553776099330690283190620771163742997193508941494641485038431328 : Int) * 32798938053386781646278763556543818471791076889165417260220610733642432883265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH3)) = q11EdgeS000G034082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P02LogY ^ 2) 2 3 q11EdgeS000G034082P02LogH3 q11EdgeS000G034082P02LogH2 q11EdgeS000G034082P02LogH3_exact hBridge32
theorem q11EdgeS000G034082P02LogH1_exact : hsum (q11EdgeS000G034082P02LogY ^ 2) 1 5 = q11EdgeS000G034082P02LogH1 := by
  have hBridge1 : q11EdgeS000G034082P02LogY = N3.frac (-101372535329) (2097650720223) := rfl
  have hInt2 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101372535329 : Int) * (-101372535329 : Int) * (4400138544052070621169729 : Int) = (10276390919029353138241 : Int) * 2097650720223 * 2097650720223 := rfl
  have hBridge6 : (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) = N3.frac (10276390919029353138241) (4400138544052070621169729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P02LogY ^ 2) = (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) := pow_two q11EdgeS000G034082P02LogY
  have hBridge8 : (q11EdgeS000G034082P02LogY ^ 2) = N3.frac (10276390919029353138241) (4400138544052070621169729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P02LogH1 = N3.frac (48174147445166691367911760919977979960252387428485470659731748887821170113054321127894648484705442443) (144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P02LogH2 = N3.frac (6570750516493553776099330690283190620771163742997193508941494641485038431328) (32798938053386781646278763556543818471791076889165417260220610733642432883265) := rfl
  have hInt19 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32798938053386781646278763556543818471791076889165417260220610733642432883265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10276390919029353138241 : Int) * (6570750516493553776099330690283190620771163742997193508941494641485038431328 : Int) * (144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185 : Int) = (67523600938901787895003078582179392849138216315328459793146764452786997171857735377039968569214048 : Int) * 4400138544052070621169729 * 32798938053386781646278763556543818471791076889165417260220610733642432883265 := rfl
  have hBridge23 : ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH2) = N3.frac (67523600938901787895003078582179392849138216315328459793146764452786997171857735377039968569214048) (144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185 + (67523600938901787895003078582179392849138216315328459793146764452786997171857735377039968569214048 : Int) * 3) * (144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185 : Int) = (48174147445166691367911760919977979960252387428485470659731748887821170113054321127894648484705442443 : Int) * 3 * 144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH2)) = N3.frac (48174147445166691367911760919977979960252387428485470659731748887821170113054321127894648484705442443) (144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48174147445166691367911760919977979960252387428485470659731748887821170113054321127894648484705442443 : Int) * 144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185 = (48174147445166691367911760919977979960252387428485470659731748887821170113054321127894648484705442443 : Int) * 144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH2)) = q11EdgeS000G034082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P02LogY ^ 2) 1 4 q11EdgeS000G034082P02LogH2 q11EdgeS000G034082P02LogH1 q11EdgeS000G034082P02LogH2_exact hBridge32
theorem q11EdgeS000G034082P02LogH0_exact : hsum (q11EdgeS000G034082P02LogY ^ 2) 0 6 = q11EdgeS000G034082P02LogH0 := by
  have hBridge1 : q11EdgeS000G034082P02LogY = N3.frac (-101372535329) (2097650720223) := rfl
  have hInt2 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101372535329 : Int) * (-101372535329 : Int) * (4400138544052070621169729 : Int) = (10276390919029353138241 : Int) * 2097650720223 * 2097650720223 := rfl
  have hBridge6 : (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) = N3.frac (10276390919029353138241) (4400138544052070621169729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P02LogY ^ 2) = (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) := pow_two q11EdgeS000G034082P02LogY
  have hBridge8 : (q11EdgeS000G034082P02LogY ^ 2) = N3.frac (10276390919029353138241) (4400138544052070621169729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P02LogH0 = N3.frac (635522485774940763998726321716327295009861885420022358943557678259933331574869831744278533945226046938705818002025502060527628) (635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P02LogH1 = N3.frac (48174147445166691367911760919977979960252387428485470659731748887821170113054321127894648484705442443) (144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185) := rfl
  have hInt19 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10276390919029353138241 : Int) * (48174147445166691367911760919977979960252387428485470659731748887821170113054321127894648484705442443 : Int) * (635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865 : Int) = (495056371337492100024084402770371694253275470102607068624546907768328877742826541800021264363733617769378035143194447762763 : Int) * 4400138544052070621169729 * 144319871532683368740050273524187401702209747636510426599815806370105149347647390177552825548408685185 := rfl
  have hBridge23 : ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH1) = N3.frac (495056371337492100024084402770371694253275470102607068624546907768328877742826541800021264363733617769378035143194447762763) (635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865 + (495056371337492100024084402770371694253275470102607068624546907768328877742826541800021264363733617769378035143194447762763 : Int) * 1) * (635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865 : Int) = (635522485774940763998726321716327295009861885420022358943557678259933331574869831744278533945226046938705818002025502060527628 : Int) * 1 * 635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH1)) = N3.frac (635522485774940763998726321716327295009861885420022358943557678259933331574869831744278533945226046938705818002025502060527628) (635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (635522485774940763998726321716327295009861885420022358943557678259933331574869831744278533945226046938705818002025502060527628 : Int) * 635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865 = (635522485774940763998726321716327295009861885420022358943557678259933331574869831744278533945226046938705818002025502060527628 : Int) * 635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P02LogY ^ 2) * q11EdgeS000G034082P02LogH1)) = q11EdgeS000G034082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P02LogY ^ 2) 0 5 q11EdgeS000G034082P02LogH1 q11EdgeS000G034082P02LogH0 q11EdgeS000G034082P02LogH1_exact hBridge32
theorem q11EdgeS000G034082P02LogP0_exact : (q11EdgeS000G034082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P02LogP0 := by
  have hBridge1 : q11EdgeS000G034082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G034082P02LogP1_exact : (q11EdgeS000G034082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P02LogP1 := by
  have hBridge1 : q11EdgeS000G034082P02LogP1 = N3.frac (10276390919029353138241) (4400138544052070621169729) := rfl
  have hBridge2 : q11EdgeS000G034082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P02LogY = N3.frac (-101372535329) (2097650720223) := rfl
  have hInt4 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101372535329 : Int) * (-101372535329 : Int) * (4400138544052070621169729 : Int) = (10276390919029353138241 : Int) * 2097650720223 * 2097650720223 := rfl
  have hBridge8 : (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) = N3.frac (10276390919029353138241) (4400138544052070621169729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P02LogY ^ 2) = (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) := pow_two q11EdgeS000G034082P02LogY
  have hBridge10 : (q11EdgeS000G034082P02LogY ^ 2) = N3.frac (10276390919029353138241) (4400138544052070621169729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10276390919029353138241 : Int) * (4400138544052070621169729 : Int) = (10276390919029353138241 : Int) * 1 * 4400138544052070621169729 := rfl
  have hBridge15 : (q11EdgeS000G034082P02LogP0 * (q11EdgeS000G034082P02LogY ^ 2)) = N3.frac (10276390919029353138241) (4400138544052070621169729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10276390919029353138241 : Int) * 4400138544052070621169729 = (10276390919029353138241 : Int) * 4400138544052070621169729 := rfl
  have hBridge19 : (q11EdgeS000G034082P02LogP0 * (q11EdgeS000G034082P02LogY ^ 2)) = q11EdgeS000G034082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P02LogY ^ 2) 0 q11EdgeS000G034082P02LogP0 q11EdgeS000G034082P02LogP1 q11EdgeS000G034082P02LogP0_exact hBridge19
theorem q11EdgeS000G034082P02LogP2_exact : (q11EdgeS000G034082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P02LogP2 := by
  have hBridge1 : q11EdgeS000G034082P02LogP2 = N3.frac (105604210320708953207528789673682595256574081) (19361219206852675830440605227458153429892225933441) := rfl
  have hBridge2 : q11EdgeS000G034082P02LogP1 = N3.frac (10276390919029353138241) (4400138544052070621169729) := rfl
  have hBridge3 : q11EdgeS000G034082P02LogY = N3.frac (-101372535329) (2097650720223) := rfl
  have hInt4 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101372535329 : Int) * (-101372535329 : Int) * (4400138544052070621169729 : Int) = (10276390919029353138241 : Int) * 2097650720223 * 2097650720223 := rfl
  have hBridge8 : (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) = N3.frac (10276390919029353138241) (4400138544052070621169729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P02LogY ^ 2) = (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) := pow_two q11EdgeS000G034082P02LogY
  have hBridge10 : (q11EdgeS000G034082P02LogY ^ 2) = N3.frac (10276390919029353138241) (4400138544052070621169729) := hBridge9.trans hBridge8
  have hInt11 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19361219206852675830440605227458153429892225933441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10276390919029353138241 : Int) * (10276390919029353138241 : Int) * (19361219206852675830440605227458153429892225933441 : Int) = (105604210320708953207528789673682595256574081 : Int) * 4400138544052070621169729 * 4400138544052070621169729 := rfl
  have hBridge15 : (q11EdgeS000G034082P02LogP1 * (q11EdgeS000G034082P02LogY ^ 2)) = N3.frac (105604210320708953207528789673682595256574081) (19361219206852675830440605227458153429892225933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19361219206852675830440605227458153429892225933441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19361219206852675830440605227458153429892225933441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105604210320708953207528789673682595256574081 : Int) * 19361219206852675830440605227458153429892225933441 = (105604210320708953207528789673682595256574081 : Int) * 19361219206852675830440605227458153429892225933441 := rfl
  have hBridge19 : (q11EdgeS000G034082P02LogP1 * (q11EdgeS000G034082P02LogY ^ 2)) = q11EdgeS000G034082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P02LogY ^ 2) 1 q11EdgeS000G034082P02LogP1 q11EdgeS000G034082P02LogP2 q11EdgeS000G034082P02LogP1_exact hBridge19
theorem q11EdgeS000G034082P02LogP3_exact : (q11EdgeS000G034082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P02LogP3 := by
  have hBridge1 : q11EdgeS000G034082P02LogP3 = N3.frac (1085230147950999379368220185482319788108289379537292308863650531521) (85192046891913718561763022224789138887769030880949135740832755152318007489) := rfl
  have hBridge2 : q11EdgeS000G034082P02LogP2 = N3.frac (105604210320708953207528789673682595256574081) (19361219206852675830440605227458153429892225933441) := rfl
  have hBridge3 : q11EdgeS000G034082P02LogY = N3.frac (-101372535329) (2097650720223) := rfl
  have hInt4 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101372535329 : Int) * (-101372535329 : Int) * (4400138544052070621169729 : Int) = (10276390919029353138241 : Int) * 2097650720223 * 2097650720223 := rfl
  have hBridge8 : (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) = N3.frac (10276390919029353138241) (4400138544052070621169729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P02LogY ^ 2) = (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) := pow_two q11EdgeS000G034082P02LogY
  have hBridge10 : (q11EdgeS000G034082P02LogY ^ 2) = N3.frac (10276390919029353138241) (4400138544052070621169729) := hBridge9.trans hBridge8
  have hInt11 : (19361219206852675830440605227458153429892225933441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85192046891913718561763022224789138887769030880949135740832755152318007489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105604210320708953207528789673682595256574081 : Int) * (10276390919029353138241 : Int) * (85192046891913718561763022224789138887769030880949135740832755152318007489 : Int) = (1085230147950999379368220185482319788108289379537292308863650531521 : Int) * 19361219206852675830440605227458153429892225933441 * 4400138544052070621169729 := rfl
  have hBridge15 : (q11EdgeS000G034082P02LogP2 * (q11EdgeS000G034082P02LogY ^ 2)) = N3.frac (1085230147950999379368220185482319788108289379537292308863650531521) (85192046891913718561763022224789138887769030880949135740832755152318007489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85192046891913718561763022224789138887769030880949135740832755152318007489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85192046891913718561763022224789138887769030880949135740832755152318007489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1085230147950999379368220185482319788108289379537292308863650531521 : Int) * 85192046891913718561763022224789138887769030880949135740832755152318007489 = (1085230147950999379368220185482319788108289379537292308863650531521 : Int) * 85192046891913718561763022224789138887769030880949135740832755152318007489 := rfl
  have hBridge19 : (q11EdgeS000G034082P02LogP2 * (q11EdgeS000G034082P02LogY ^ 2)) = q11EdgeS000G034082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P02LogY ^ 2) 2 q11EdgeS000G034082P02LogP2 q11EdgeS000G034082P02LogP3 q11EdgeS000G034082P02LogP2_exact hBridge19
theorem q11EdgeS000G034082P02LogP4_exact : (q11EdgeS000G034082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P02LogP4 := by
  have hBridge1 : q11EdgeS000G034082P02LogP4 = N3.frac (11152249237460531389670320438959707275916618362502887550690551789068828461470649040994561) (374856809175800957766364346816071173252492851003923185973547549013260128175707506954682663762100481) := rfl
  have hBridge2 : q11EdgeS000G034082P02LogP3 = N3.frac (1085230147950999379368220185482319788108289379537292308863650531521) (85192046891913718561763022224789138887769030880949135740832755152318007489) := rfl
  have hBridge3 : q11EdgeS000G034082P02LogY = N3.frac (-101372535329) (2097650720223) := rfl
  have hInt4 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101372535329 : Int) * (-101372535329 : Int) * (4400138544052070621169729 : Int) = (10276390919029353138241 : Int) * 2097650720223 * 2097650720223 := rfl
  have hBridge8 : (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) = N3.frac (10276390919029353138241) (4400138544052070621169729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P02LogY ^ 2) = (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) := pow_two q11EdgeS000G034082P02LogY
  have hBridge10 : (q11EdgeS000G034082P02LogY ^ 2) = N3.frac (10276390919029353138241) (4400138544052070621169729) := hBridge9.trans hBridge8
  have hInt11 : (85192046891913718561763022224789138887769030880949135740832755152318007489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (374856809175800957766364346816071173252492851003923185973547549013260128175707506954682663762100481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1085230147950999379368220185482319788108289379537292308863650531521 : Int) * (10276390919029353138241 : Int) * (374856809175800957766364346816071173252492851003923185973547549013260128175707506954682663762100481 : Int) = (11152249237460531389670320438959707275916618362502887550690551789068828461470649040994561 : Int) * 85192046891913718561763022224789138887769030880949135740832755152318007489 * 4400138544052070621169729 := rfl
  have hBridge15 : (q11EdgeS000G034082P02LogP3 * (q11EdgeS000G034082P02LogY ^ 2)) = N3.frac (11152249237460531389670320438959707275916618362502887550690551789068828461470649040994561) (374856809175800957766364346816071173252492851003923185973547549013260128175707506954682663762100481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (374856809175800957766364346816071173252492851003923185973547549013260128175707506954682663762100481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (374856809175800957766364346816071173252492851003923185973547549013260128175707506954682663762100481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11152249237460531389670320438959707275916618362502887550690551789068828461470649040994561 : Int) * 374856809175800957766364346816071173252492851003923185973547549013260128175707506954682663762100481 = (11152249237460531389670320438959707275916618362502887550690551789068828461470649040994561 : Int) * 374856809175800957766364346816071173252492851003923185973547549013260128175707506954682663762100481 := rfl
  have hBridge19 : (q11EdgeS000G034082P02LogP3 * (q11EdgeS000G034082P02LogY ^ 2)) = q11EdgeS000G034082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P02LogY ^ 2) 3 q11EdgeS000G034082P02LogP3 q11EdgeS000G034082P02LogP4 q11EdgeS000G034082P02LogP3_exact hBridge19
theorem q11EdgeS000G034082P02LogP5_exact : (q11EdgeS000G034082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P02LogP5 := by
  have hBridge1 : q11EdgeS000G034082P02LogP5 = N3.frac (114604872790591432907287797176407942412387316431512197765978324893323209929102826384406028692255866425162107201) (1649421894554813693243382434580667333287295090779012342532293847667961045966563649876567565404837177456977766147746253539649) := rfl
  have hBridge2 : q11EdgeS000G034082P02LogP4 = N3.frac (11152249237460531389670320438959707275916618362502887550690551789068828461470649040994561) (374856809175800957766364346816071173252492851003923185973547549013260128175707506954682663762100481) := rfl
  have hBridge3 : q11EdgeS000G034082P02LogY = N3.frac (-101372535329) (2097650720223) := rfl
  have hInt4 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101372535329 : Int) * (-101372535329 : Int) * (4400138544052070621169729 : Int) = (10276390919029353138241 : Int) * 2097650720223 * 2097650720223 := rfl
  have hBridge8 : (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) = N3.frac (10276390919029353138241) (4400138544052070621169729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P02LogY ^ 2) = (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) := pow_two q11EdgeS000G034082P02LogY
  have hBridge10 : (q11EdgeS000G034082P02LogY ^ 2) = N3.frac (10276390919029353138241) (4400138544052070621169729) := hBridge9.trans hBridge8
  have hInt11 : (374856809175800957766364346816071173252492851003923185973547549013260128175707506954682663762100481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1649421894554813693243382434580667333287295090779012342532293847667961045966563649876567565404837177456977766147746253539649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11152249237460531389670320438959707275916618362502887550690551789068828461470649040994561 : Int) * (10276390919029353138241 : Int) * (1649421894554813693243382434580667333287295090779012342532293847667961045966563649876567565404837177456977766147746253539649 : Int) = (114604872790591432907287797176407942412387316431512197765978324893323209929102826384406028692255866425162107201 : Int) * 374856809175800957766364346816071173252492851003923185973547549013260128175707506954682663762100481 * 4400138544052070621169729 := rfl
  have hBridge15 : (q11EdgeS000G034082P02LogP4 * (q11EdgeS000G034082P02LogY ^ 2)) = N3.frac (114604872790591432907287797176407942412387316431512197765978324893323209929102826384406028692255866425162107201) (1649421894554813693243382434580667333287295090779012342532293847667961045966563649876567565404837177456977766147746253539649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1649421894554813693243382434580667333287295090779012342532293847667961045966563649876567565404837177456977766147746253539649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1649421894554813693243382434580667333287295090779012342532293847667961045966563649876567565404837177456977766147746253539649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114604872790591432907287797176407942412387316431512197765978324893323209929102826384406028692255866425162107201 : Int) * 1649421894554813693243382434580667333287295090779012342532293847667961045966563649876567565404837177456977766147746253539649 = (114604872790591432907287797176407942412387316431512197765978324893323209929102826384406028692255866425162107201 : Int) * 1649421894554813693243382434580667333287295090779012342532293847667961045966563649876567565404837177456977766147746253539649 := rfl
  have hBridge19 : (q11EdgeS000G034082P02LogP4 * (q11EdgeS000G034082P02LogY ^ 2)) = q11EdgeS000G034082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P02LogY ^ 2) 4 q11EdgeS000G034082P02LogP4 q11EdgeS000G034082P02LogP5 q11EdgeS000G034082P02LogP4_exact hBridge19
theorem q11EdgeS000G034082P02LogP6_exact : (q11EdgeS000G034082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P02LogP6 := by
  have hBridge1 : q11EdgeS000G034082P02LogP6 = N3.frac (1177724474021748002441764537597430315693023443485012606490080933434280771384566246632886535533916923722890470436581921532505814573441) (7257684853634025874999619819618333211288734634316336707226710578763012151336246286989329661814023356781603695120386331290507301573779795419060085121) := rfl
  have hBridge2 : q11EdgeS000G034082P02LogP5 = N3.frac (114604872790591432907287797176407942412387316431512197765978324893323209929102826384406028692255866425162107201) (1649421894554813693243382434580667333287295090779012342532293847667961045966563649876567565404837177456977766147746253539649) := rfl
  have hBridge3 : q11EdgeS000G034082P02LogY = N3.frac (-101372535329) (2097650720223) := rfl
  have hInt4 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101372535329 : Int) * (-101372535329 : Int) * (4400138544052070621169729 : Int) = (10276390919029353138241 : Int) * 2097650720223 * 2097650720223 := rfl
  have hBridge8 : (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) = N3.frac (10276390919029353138241) (4400138544052070621169729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P02LogY ^ 2) = (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) := pow_two q11EdgeS000G034082P02LogY
  have hBridge10 : (q11EdgeS000G034082P02LogY ^ 2) = N3.frac (10276390919029353138241) (4400138544052070621169729) := hBridge9.trans hBridge8
  have hInt11 : (1649421894554813693243382434580667333287295090779012342532293847667961045966563649876567565404837177456977766147746253539649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7257684853634025874999619819618333211288734634316336707226710578763012151336246286989329661814023356781603695120386331290507301573779795419060085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114604872790591432907287797176407942412387316431512197765978324893323209929102826384406028692255866425162107201 : Int) * (10276390919029353138241 : Int) * (7257684853634025874999619819618333211288734634316336707226710578763012151336246286989329661814023356781603695120386331290507301573779795419060085121 : Int) = (1177724474021748002441764537597430315693023443485012606490080933434280771384566246632886535533916923722890470436581921532505814573441 : Int) * 1649421894554813693243382434580667333287295090779012342532293847667961045966563649876567565404837177456977766147746253539649 * 4400138544052070621169729 := rfl
  have hBridge15 : (q11EdgeS000G034082P02LogP5 * (q11EdgeS000G034082P02LogY ^ 2)) = N3.frac (1177724474021748002441764537597430315693023443485012606490080933434280771384566246632886535533916923722890470436581921532505814573441) (7257684853634025874999619819618333211288734634316336707226710578763012151336246286989329661814023356781603695120386331290507301573779795419060085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7257684853634025874999619819618333211288734634316336707226710578763012151336246286989329661814023356781603695120386331290507301573779795419060085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7257684853634025874999619819618333211288734634316336707226710578763012151336246286989329661814023356781603695120386331290507301573779795419060085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1177724474021748002441764537597430315693023443485012606490080933434280771384566246632886535533916923722890470436581921532505814573441 : Int) * 7257684853634025874999619819618333211288734634316336707226710578763012151336246286989329661814023356781603695120386331290507301573779795419060085121 = (1177724474021748002441764537597430315693023443485012606490080933434280771384566246632886535533916923722890470436581921532505814573441 : Int) * 7257684853634025874999619819618333211288734634316336707226710578763012151336246286989329661814023356781603695120386331290507301573779795419060085121 := rfl
  have hBridge19 : (q11EdgeS000G034082P02LogP5 * (q11EdgeS000G034082P02LogY ^ 2)) = q11EdgeS000G034082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P02LogY ^ 2) 5 q11EdgeS000G034082P02LogP5 q11EdgeS000G034082P02LogP6 q11EdgeS000G034082P02LogP5_exact hBridge19
def q11EdgeS000G034082P02LogPositive : QI := ⟨((1417892386777 : Rat) / 1099511627776), ((1417892386779 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G034082P02LogPositive_exact : logPos q11EdgeS000G034082P02LogArgument q11EdgeS000G034082P02LogK = q11EdgeS000G034082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G034082P02LogArgument q11EdgeS000G034082P02LogK q11EdgeS000G034082P02LogDown q11EdgeS000G034082P02LogUp q11EdgeS000G034082P02LogY q11EdgeS000G034082P02LogH0 q11EdgeS000G034082P02LogP6 q11EdgeS000G034082P02LogPositive
    q11EdgeS000G034082P02LogDown_exact q11EdgeS000G034082P02LogUp_exact q11EdgeS000G034082P02LogY_exact q11EdgeS000G034082P02LogH0_exact q11EdgeS000G034082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P02LogDown = N3.frac (998139092447) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G034082P02LogUp = N3.frac (31191846639) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G034082P02LogY = N3.frac (-101372535329) (2097650720223) := rfl
  have hBridge7 : q11EdgeS000G034082P02LogH0 = N3.frac (635522485774940763998726321716327295009861885420022358943557678259933331574869831744278533945226046938705818002025502060527628) (635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865) := rfl
  have hBridge8 : q11EdgeS000G034082P02LogP6 = N3.frac (1177724474021748002441764537597430315693023443485012606490080933434280771384566246632886535533916923722890470436581921532505814573441) (7257684853634025874999619819618333211288734634316336707226710578763012151336246286989329661814023356781603695120386331290507301573779795419060085121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998139092447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998139092446 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G034082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2097650720223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097650720222 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-101372535329 : Int) * 1 < (0 : Int) * 2097650720223 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101372535328 rfl
  have hBridge16 : q11EdgeS000G034082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G034082P02LogY) = N3.frac (101372535329) (2097650720223) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-101372535329) (2097650720223))
  have hInt18 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1332065744649828690649672044799804144874894381799029051481506937600833579757963199995882120069692670086360210241336274831792454855599364895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-101372535329 : Int) * (635522485774940763998726321716327295009861885420022358943557678259933331574869831744278533945226046938705818002025502060527628 : Int) * (1332065744649828690649672044799804144874894381799029051481506937600833579757963199995882120069692670086360210241336274831792454855599364895 : Int) = (-64424525641594082541343135359190608629514229383151766585975719856354306900258163227073161375978753194184967832948174401189799265810569612 : Int) * 2097650720223 * 635027429403603271898702237313556923315608609949919751874933131352165002697127005202478512680862313320936439966882307612764865 := rfl
  have hBridge22 : (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogH0) = N3.frac (-64424525641594082541343135359190608629514229383151766585975719856354306900258163227073161375978753194184967832948174401189799265810569612) (1332065744649828690649672044799804144874894381799029051481506937600833579757963199995882120069692670086360210241336274831792454855599364895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1332065744649828690649672044799804144874894381799029051481506937600833579757963199995882120069692670086360210241336274831792454855599364895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1332065744649828690649672044799804144874894381799029051481506937600833579757963199995882120069692670086360210241336274831792454855599364895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-64424525641594082541343135359190608629514229383151766585975719856354306900258163227073161375978753194184967832948174401189799265810569612 : Int) * (1332065744649828690649672044799804144874894381799029051481506937600833579757963199995882120069692670086360210241336274831792454855599364895 : Int) = (-128849051283188165082686270718381217259028458766303533171951439712708613800516326454146322751957506388369935665896348802379598531621139224 : Int) * 1 * 1332065744649828690649672044799804144874894381799029051481506937600833579757963199995882120069692670086360210241336274831792454855599364895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogH0)) = N3.frac (-128849051283188165082686270718381217259028458766303533171951439712708613800516326454146322751957506388369935665896348802379598531621139224) (1332065744649828690649672044799804144874894381799029051481506937600833579757963199995882120069692670086360210241336274831792454855599364895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7257684853634025874999619819618333211288734634316336707226710578763012151336246286989329661814023356781603695120386331290507301573779795419060085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15224087860376972715551970284473582005634614639679988225129081734485405607683377695748476919420163115034275082386236498521537322189279449233196983655777336101983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101372535329 : Int) * (1177724474021748002441764537597430315693023443485012606490080933434280771384566246632886535533916923722890470436581921532505814573441 : Int) * (15224087860376972715551970284473582005634614639679988225129081734485405607683377695748476919420163115034275082386236498521537322189279449233196983655777336101983 : Int) = (119388915850597592091862953852694853457206642143509675333426104112635924796887314082133217616660407227849712420329830894556651509744070837597089 : Int) * 2097650720223 * 7257684853634025874999619819618333211288734634316336707226710578763012151336246286989329661814023356781603695120386331290507301573779795419060085121 := rfl
  have hBridge32 : ((-q11EdgeS000G034082P02LogY) * q11EdgeS000G034082P02LogP6) = N3.frac (119388915850597592091862953852694853457206642143509675333426104112635924796887314082133217616660407227849712420329830894556651509744070837597089) (15224087860376972715551970284473582005634614639679988225129081734485405607683377695748476919420163115034275082386236498521537322189279449233196983655777336101983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2097650720223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-101372535329 : Int) * (-101372535329 : Int) * (4400138544052070621169729 : Int) = (10276390919029353138241 : Int) * 2097650720223 * 2097650720223 := rfl
  have hBridge37 : (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) = N3.frac (10276390919029353138241) (4400138544052070621169729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G034082P02LogY ^ 2) = (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogY) := pow_two q11EdgeS000G034082P02LogY
  have hBridge39 : (q11EdgeS000G034082P02LogY ^ 2) = N3.frac (10276390919029353138241) (4400138544052070621169729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4400138544052070621169729 - (10276390919029353138241 : Int) * 1) * (4400138544052070621169729 : Int) = (4389862153133041268031488 : Int) * 1 * 4400138544052070621169729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G034082P02LogY ^ 2)) = N3.frac (4389862153133041268031488) (4400138544052070621169729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15224087860376972715551970284473582005634614639679988225129081734485405607683377695748476919420163115034275082386236498521537322189279449233196983655777336101983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4400138544052070621169729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15188532462138350448794965720735393755413826985621707969040507805851575951514937713734665661630010576695320586646531490132533540362737879512006483530178180939776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4389862153133041268031488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (119388915850597592091862953852694853457206642143509675333426104112635924796887314082133217616660407227849712420329830894556651509744070837597089 : Int) * 4400138544052070621169729 * (15188532462138350448794965720735393755413826985621707969040507805851575951514937713734665661630010576695320586646531490132533540362737879512006483530178180939776 : Int) = (119388915850597592091862953852694853457206642143509675333426104112635924796887314082133217616660407227849712420329830894556651509744070837597089 : Int) * 15224087860376972715551970284473582005634614639679988225129081734485405607683377695748476919420163115034275082386236498521537322189279449233196983655777336101983 * (4389862153133041268031488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G034082P02LogY) * q11EdgeS000G034082P02LogP6) / ((1 : Rat) - (q11EdgeS000G034082P02LogY ^ 2))) = N3.frac (119388915850597592091862953852694853457206642143509675333426104112635924796887314082133217616660407227849712420329830894556651509744070837597089) (15188532462138350448794965720735393755413826985621707969040507805851575951514937713734665661630010576695320586646531490132533540362737879512006483530178180939776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15188532462138350448794965720735393755413826985621707969040507805851575951514937713734665661630010576695320586646531490132533540362737879512006483530178180939776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7594266231069175224397482860367696877706913492810853984520253902925787975757468856867332830815005288347660293323265745066266770181368939756003241765089090469888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (119388915850597592091862953852694853457206642143509675333426104112635924796887314082133217616660407227849712420329830894556651509744070837597089 : Int) * (7594266231069175224397482860367696877706913492810853984520253902925787975757468856867332830815005288347660293323265745066266770181368939756003241765089090469888 : Int) = (119388915850597592091862953852694853457206642143509675333426104112635924796887314082133217616660407227849712420329830894556651509744070837597089 : Int) * 1 * 15188532462138350448794965720735393755413826985621707969040507805851575951514937713734665661630010576695320586646531490132533540362737879512006483530178180939776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G034082P02LogY) * q11EdgeS000G034082P02LogP6) / ((1 : Rat) - (q11EdgeS000G034082P02LogY ^ 2)))) = N3.frac (119388915850597592091862953852694853457206642143509675333426104112635924796887314082133217616660407227849712420329830894556651509744070837597089) (7594266231069175224397482860367696877706913492810853984520253902925787975757468856867332830815005288347660293323265745066266770181368939756003241765089090469888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G034082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G034082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G034082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G034082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((31191846639 : Int) * 1099511627776 - (998139092447 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G034082P02LogUp - q11EdgeS000G034082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998139092447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998139092447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998139092447 : Int) = (1 : Int) * 1099511627776 * (998139092447 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G034082P02LogUp - q11EdgeS000G034082P02LogDown) / q11EdgeS000G034082P02LogDown) = N3.frac (1) (998139092447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1332065744649828690649672044799804144874894381799029051481506937600833579757963199995882120069692670086360210241336274831792454855599364895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7594266231069175224397482860367696877706913492810853984520253902925787975757468856867332830815005288347660293323265745066266770181368939756003241765089090469888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (417684642708804637341861557320223328273880242104596969148613964660918338666660787127703305694825290859121316132779615978644672359975291686580178297079899975843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-128849051283188165082686270718381217259028458766303533171951439712708613800516326454146322751957506388369935665896348802379598531621139224 : Int) * 7594266231069175224397482860367696877706913492810853984520253902925787975757468856867332830815005288347660293323265745066266770181368939756003241765089090469888 - (119388915850597592091862953852694853457206642143509675333426104112635924796887314082133217616660407227849712420329830894556651509744070837597089 : Int) * 1332065744649828690649672044799804144874894381799029051481506937600833579757963199995882120069692670086360210241336274831792454855599364895) * (417684642708804637341861557320223328273880242104596969148613964660918338666660787127703305694825290859121316132779615978644672359975291686580178297079899975843840 : Int) = (-40402112406797581726488239989391333789331587757647080885875081620488613628885928336966320409548938280356021451008376751996993337339600647133585359390266243831703 : Int) * 1332065744649828690649672044799804144874894381799029051481506937600833579757963199995882120069692670086360210241336274831792454855599364895 * 7594266231069175224397482860367696877706913492810853984520253902925787975757468856867332830815005288347660293323265745066266770181368939756003241765089090469888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P02LogY) * q11EdgeS000G034082P02LogP6) / ((1 : Rat) - (q11EdgeS000G034082P02LogY ^ 2))))) = N3.frac (-40402112406797581726488239989391333789331587757647080885875081620488613628885928336966320409548938280356021451008376751996993337339600647133585359390266243831703) (417684642708804637341861557320223328273880242104596969148613964660918338666660787127703305694825290859121316132779615978644672359975291686580178297079899975843840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G034082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (417684642708804637341861557320223328273880242104596969148613964660918338666660787127703305694825290859121316132779615978644672359975291686580178297079899975843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (39833511610870803579507976276419003322017692766627976336347004381267389170328215325136499948008088193809634793546640012611834751126794022233980016429891584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-40402112406797581726488239989391333789331587757647080885875081620488613628885928336966320409548938280356021451008376751996993337339600647133585359390266243831703 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 417684642708804637341861557320223328273880242104596969148613964660918338666660787127703305694825290859121316132779615978644672359975291686580178297079899975843840) * (39833511610870803579507976276419003322017692766627976336347004381267389170328215325136499948008088193809634793546640012611834751126794022233980016429891584000000000000000000000 : Int) = (51367926836661770092296718616260267675216388033972654427229433225839985912586773505733042847571224214814070223939555191000281167050103436959963619373315335113488589461610758681 : Int) * 417684642708804637341861557320223328273880242104596969148613964660918338666660787127703305694825290859121316132779615978644672359975291686580178297079899975843840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P02LogY) * q11EdgeS000G034082P02LogP6) / ((1 : Rat) - (q11EdgeS000G034082P02LogY ^ 2))))) + ((q11EdgeS000G034082P02LogK : Rat) * L2.lo)) = N3.frac (51367926836661770092296718616260267675216388033972654427229433225839985912586773505733042847571224214814070223939555191000281167050103436959963619373315335113488589461610758681) (39833511610870803579507976276419003322017692766627976336347004381267389170328215325136499948008088193809634793546640012611834751126794022233980016429891584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1332065744649828690649672044799804144874894381799029051481506937600833579757963199995882120069692670086360210241336274831792454855599364895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7594266231069175224397482860367696877706913492810853984520253902925787975757468856867332830815005288347660293323265745066266770181368939756003241765089090469888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (139228214236268212447287185773407776091293414034865656382871321553639446222220262375901101898275096953040438710926538659548224119991763895526726099026633325281280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-128849051283188165082686270718381217259028458766303533171951439712708613800516326454146322751957506388369935665896348802379598531621139224 : Int) * 7594266231069175224397482860367696877706913492810853984520253902925787975757468856867332830815005288347660293323265745066266770181368939756003241765089090469888 + (119388915850597592091862953852694853457206642143509675333426104112635924796887314082133217616660407227849712420329830894556651509744070837597089 : Int) * 1332065744649828690649672044799804144874894381799029051481506937600833579757963199995882120069692670086360210241336274831792454855599364895) * (139228214236268212447287185773407776091293414034865656382871321553639446222220262375901101898275096953040438710926538659548224119991763895526726099026633325281280 : Int) = (-13467370802265856197902498807885401228135554653737733531048148611474775650671491982338197583981463081900694539454527229509542367019400748633973095847491369383971 : Int) * 1332065744649828690649672044799804144874894381799029051481506937600833579757963199995882120069692670086360210241336274831792454855599364895 * 7594266231069175224397482860367696877706913492810853984520253902925787975757468856867332830815005288347660293323265745066266770181368939756003241765089090469888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P02LogY) * q11EdgeS000G034082P02LogP6) / ((1 : Rat) - (q11EdgeS000G034082P02LogY ^ 2))))) = N3.frac (-13467370802265856197902498807885401228135554653737733531048148611474775650671491982338197583981463081900694539454527229509542367019400748633973095847491369383971) (139228214236268212447287185773407776091293414034865656382871321553639446222220262375901101898275096953040438710926538659548224119991763895526726099026633325281280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (139228214236268212447287185773407776091293414034865656382871321553639446222220262375901101898275096953040438710926538659548224119991763895526726099026633325281280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998139092447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (19889744890895458921041026539058253727327630576409379483267331650519920888888608910843014556896442421862919815846648379935460588570251985075246585575233332183040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13467370802265856197902498807885401228135554653737733531048148611474775650671491982338197583981463081900694539454527229509542367019400748633973095847491369383971 : Int) * 998139092447 + (1 : Int) * 139228214236268212447287185773407776091293414034865656382871321553639446222220262375901101898275096953040438710926538659548224119991763895526726099026633325281280) * (19889744890895458921041026539058253727327630576409379483267331650519920888888608910843014556896442421862919815846648379935460588570251985075246585575233332183040 : Int) = (-1923910114589481201398253806476475445367141888610460071107450785861148290268404577212747148158905907124114979564922806157723341773632756979899897328909471254533 : Int) * 139228214236268212447287185773407776091293414034865656382871321553639446222220262375901101898275096953040438710926538659548224119991763895526726099026633325281280 * 998139092447 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P02LogY) * q11EdgeS000G034082P02LogP6) / ((1 : Rat) - (q11EdgeS000G034082P02LogY ^ 2))))) + ((q11EdgeS000G034082P02LogUp - q11EdgeS000G034082P02LogDown) / q11EdgeS000G034082P02LogDown)) = N3.frac (-1923910114589481201398253806476475445367141888610460071107450785861148290268404577212747148158905907124114979564922806157723341773632756979899897328909471254533) (19889744890895458921041026539058253727327630576409379483267331650519920888888608910843014556896442421862919815846648379935460588570251985075246585575233332183040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G034082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (19889744890895458921041026539058253727327630576409379483267331650519920888888608910843014556896442421862919815846648379935460588570251985075246585575233332183040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1896833886231943027595617917924714443905604417458475063635571637203209008110867396435071426095623247324268323502220952981515940529847334392094286496661504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1923910114589481201398253806476475445367141888610460071107450785861148290268404577212747148158905907124114979564922806157723341773632756979899897328909471254533 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 19889744890895458921041026539058253727327630576409379483267331650519920888888608910843014556896442421862919815846648379935460588570251985075246585575233332183040) * (1896833886231943027595617917924714443905604417458475063635571637203209008110867396435071426095623247324268323502220952981515940529847334392094286496661504000000000000000000000 : Int) = (2446091754128651386719483509683337543530156835840211445654150087918770127770162974313535137834520230192156285253756744039563469853020461843809786213843268163677780825420286219 : Int) * 19889744890895458921041026539058253727327630576409379483267331650519920888888608910843014556896442421862919815846648379935460588570251985075246585575233332183040 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P02LogY) * q11EdgeS000G034082P02LogP6) / ((1 : Rat) - (q11EdgeS000G034082P02LogY ^ 2))))) + ((q11EdgeS000G034082P02LogUp - q11EdgeS000G034082P02LogDown) / q11EdgeS000G034082P02LogDown)) + ((q11EdgeS000G034082P02LogK : Rat) * L2.hi)) = N3.frac (2446091754128651386719483509683337543530156835840211445654150087918770127770162974313535137834520230192156285253756744039563469853020461843809786213843268163677780825420286219) (1896833886231943027595617917924714443905604417458475063635571637203209008110867396435071426095623247324268323502220952981515940529847334392094286496661504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (39833511610870803579507976276419003322017692766627976336347004381267389170328215325136499948008088193809634793546640012611834751126794022233980016429891584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1417892386777 : Int) * 39833511610870803579507976276419003322017692766627976336347004381267389170328215325136499948008088193809634793546640012611834751126794022233980016429891584000000000000000000000 ≤ (51367926836661770092296718616260267675216388033972654427229433225839985912586773505733042847571224214814070223939555191000281167050103436959963619373315335113488589461610758681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9511561398119274266935490475487787967691835590036884511926996705197168311787014841466408505827811311204127139105974744654439779627869030993780603269583924937844740260632723456 rfl
  have hInt115 : (51367926836661770092296718616260267675216388033972654427229433225839985912586773505733042847571224214814070223939555191000281167050103436959963619373315335113488589461610758681 : Int) * 1099511627776 < ((1417892386777 : Int)+1) * 39833511610870803579507976276419003322017692766627976336347004381267389170328215325136499948008088193809634793546640012611834751126794022233980016429891584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30321950212751529312572485800931215354325857176591091824420007676070220858541200483670091442180276882605507654440665267957394971498924991240199413160307659062155259739367276543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P02LogY) * q11EdgeS000G034082P02LogP6) / ((1 : Rat) - (q11EdgeS000G034082P02LogY ^ 2))))) + ((q11EdgeS000G034082P02LogK : Rat) * L2.lo))) = N3.frac (1417892386777) 1099511627776 := root129_rdn_cert (1417892386777 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1896833886231943027595617917924714443905604417458475063635571637203209008110867396435071426095623247324268323502220952981515940529847334392094286496661504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1417892386779 : Int)-1) * 1896833886231943027595617917924714443905604417458475063635571637203209008110867396435071426095623247324268323502220952981515940529847334392094286496661504000000000000000000000 < (2446091754128651386719483509683337543530156835840211445654150087918770127770162974313535137834520230192156285253756744039563469853020461843809786213843268163677780825420286219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645642429512774165899649407887556318347002564784621640921334137427659521094542735774382214510163133682763851194864248042488562954942734533059968273841082121219779984510418943 rfl
  have hInt119 : (2446091754128651386719483509683337543530156835840211445654150087918770127770162974313535137834520230192156285253756744039563469853020461843809786213843268163677780825420286219 : Int) * 1099511627776 ≤ (1417892386779 : Int) * 1896833886231943027595617917924714443905604417458475063635571637203209008110867396435071426095623247324268323502220952981515940529847334392094286496661504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1251191456719168861695968510037158125558601852673853422714237499775549487016324660660689211585460113641504472307356704939027377574904599859034318222820421878780220015489581056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P02LogY) * q11EdgeS000G034082P02LogP6) / ((1 : Rat) - (q11EdgeS000G034082P02LogY ^ 2))))) + ((q11EdgeS000G034082P02LogUp - q11EdgeS000G034082P02LogDown) / q11EdgeS000G034082P02LogDown)) + ((q11EdgeS000G034082P02LogK : Rat) * L2.hi))) = N3.frac (1417892386779) 1099511627776 := root129_rup_cert (1417892386779 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G034082P02LogPositive.lo = N3.frac (1417892386777) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G034082P02LogPositive.hi = N3.frac (1417892386779) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1417892386777 : Int) * 1099511627776 = (1417892386777 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P02LogY) * q11EdgeS000G034082P02LogP6) / ((1 : Rat) - (q11EdgeS000G034082P02LogY ^ 2))))) + ((q11EdgeS000G034082P02LogK : Rat) * L2.lo))) = q11EdgeS000G034082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1417892386779 : Int) * 1099511627776 = (1417892386779 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G034082P02LogY * q11EdgeS000G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P02LogY) * q11EdgeS000G034082P02LogP6) / ((1 : Rat) - (q11EdgeS000G034082P02LogY ^ 2))))) + ((q11EdgeS000G034082P02LogUp - q11EdgeS000G034082P02LogDown) / q11EdgeS000G034082P02LogDown)) + ((q11EdgeS000G034082P02LogK : Rat) * L2.hi))) = q11EdgeS000G034082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G034082P02LogValue : QI := ⟨((1417892386777 : Rat) / 1099511627776), ((1417892386779 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G034082P02LogValue_exact : logI q11EdgeS000G034082P02LogArgument = q11EdgeS000G034082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G034082P02LogArgument q11EdgeS000G034082P02LogK q11EdgeS000G034082P02LogPositive q11EdgeS000G034082P02LogValue q11EdgeS000G034082P02LogK_exact q11EdgeS000G034082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P02LogArgument = N3.frac (5681715810305410949536636951256100309252041) (1564689893027194140345171817223076025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564689893027194140345171817223076025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564689893027194140345171817223076024999999 rfl
  have hInt7 : (0 : Int) * 1564689893027194140345171817223076025000000 < (5681715810305410949536636951256100309252041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5681715810305410949536636951256100309252040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G034082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P02LogPositive.lo = N3.frac (1417892386777) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G034082P02LogPositive.hi = N3.frac (1417892386779) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G034082P02LogValue.lo = N3.frac (1417892386777) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G034082P02LogValue.hi = N3.frac (1417892386779) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1417892386777 : Int) * 1099511627776 = (1417892386777 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G034082P02LogPositive.lo = q11EdgeS000G034082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1417892386779 : Int) * 1099511627776 = (1417892386779 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G034082P02LogPositive.hi = q11EdgeS000G034082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G034082P02AtanMagnitude : Rat := ((2382430652041418409821 : Rat) / 75762777925000000000)
def q11EdgeS000G034082P02AtanReduced : Rat := ((75762777925000000000 : Rat) / 2382430652041418409821)
def q11EdgeS000G034082P02AtanRatio : Rat := ((75762777925000000000 : Rat) / 2382430652041418409821)
def q11EdgeS000G034082P02AtanDown : Rat := ((34965154267 : Rat) / 1099511627776)
def q11EdgeS000G034082P02AtanUp : Rat := ((8741288567 : Rat) / 274877906944)
def q11EdgeS000G034082P02AtanIndex : Nat := 0
theorem q11EdgeS000G034082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G034082P02AtanArgument = q11EdgeS000G034082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G034082P02AtanArgument = N3.frac (2382430652041418409821) (75762777925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (0 : Int) * 75762777925000000000 ≤ (2382430652041418409821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382430652041418409821 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G034082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G034082P02AtanMagnitude = N3.frac (2382430652041418409821) (75762777925000000000) := rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382430652041418409821 : Int) * 75762777925000000000 = (2382430652041418409821 : Int) * 75762777925000000000 := rfl
  have hBridge11 : q11EdgeS000G034082P02AtanArgument = q11EdgeS000G034082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G034082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G034082P02AtanMagnitude = q11EdgeS000G034082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G034082P02AtanMagnitude = N3.frac (2382430652041418409821) (75762777925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (1 : Int) * 75762777925000000000 < (2382430652041418409821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2306667874116418409820 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G034082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2382430652041418409821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382430652041418409821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 75762777925000000000 * (2382430652041418409821 : Int) = (75762777925000000000 : Int) * 1 * (2382430652041418409821 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G034082P02AtanMagnitude) = N3.frac (75762777925000000000) (2382430652041418409821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G034082P02AtanReduced = N3.frac (75762777925000000000) (2382430652041418409821) := rfl
  have hInt14 : (2382430652041418409821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2382430652041418409821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (75762777925000000000 : Int) * 2382430652041418409821 = (75762777925000000000 : Int) * 2382430652041418409821 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G034082P02AtanMagnitude) = q11EdgeS000G034082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G034082P02AtanIndex_exact : atIdx q11EdgeS000G034082P02AtanReduced = q11EdgeS000G034082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G034082P02AtanReduced = N3.frac (75762777925000000000) (2382430652041418409821) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2382430652041418409821 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382430652041418409820 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (75762777925000000000 : Int) * 8 < (1 : Int) * 2382430652041418409821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1776328428641418409820 rfl
  have hBridge13 : q11EdgeS000G034082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G034082P02AtanIndex]
theorem q11EdgeS000G034082P02AtanRatio_exact : (q11EdgeS000G034082P02AtanReduced - (q11EdgeS000G034082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G034082P02AtanReduced * ((q11EdgeS000G034082P02AtanIndex : Rat) / 4)) = q11EdgeS000G034082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G034082P02AtanReduced = N3.frac (75762777925000000000) (2382430652041418409821) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G034082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G034082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G034082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G034082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2382430652041418409821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2382430652041418409821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((75762777925000000000 : Int) * 1 - (0 : Int) * 2382430652041418409821) * (2382430652041418409821 : Int) = (75762777925000000000 : Int) * 2382430652041418409821 * 1 := rfl
  have hBridge16 : (q11EdgeS000G034082P02AtanReduced - ((q11EdgeS000G034082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (75762777925000000000) (2382430652041418409821) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2382430652041418409821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75762777925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2382430652041418409821 * 1 := rfl
  have hBridge22 : (q11EdgeS000G034082P02AtanReduced * ((q11EdgeS000G034082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G034082P02AtanReduced * ((q11EdgeS000G034082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2382430652041418409821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2382430652041418409821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (75762777925000000000 : Int) * 1 * (2382430652041418409821 : Int) = (75762777925000000000 : Int) * 2382430652041418409821 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P02AtanReduced - ((q11EdgeS000G034082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P02AtanReduced * ((q11EdgeS000G034082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (75762777925000000000) (2382430652041418409821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G034082P02AtanRatio = N3.frac (75762777925000000000) (2382430652041418409821) := rfl
  have hInt35 : (2382430652041418409821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2382430652041418409821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (75762777925000000000 : Int) * 2382430652041418409821 = (75762777925000000000 : Int) * 2382430652041418409821 := rfl
  have hBridge38 : ((q11EdgeS000G034082P02AtanReduced - ((q11EdgeS000G034082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P02AtanReduced * ((q11EdgeS000G034082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G034082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G034082P02AtanDown_exact : rdn q11EdgeS000G034082P02AtanRatio = q11EdgeS000G034082P02AtanDown := by
  have hBridge1 : q11EdgeS000G034082P02AtanRatio = N3.frac (75762777925000000000) (2382430652041418409821) := rfl
  have hInt2 : 0 < (2382430652041418409821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34965154267 : Int) * 2382430652041418409821 ≤ (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2090756471914907143793 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 < ((34965154267 : Int)+1) * 2382430652041418409821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291674180126511266027 rfl
  have hBridge5 : (rdn q11EdgeS000G034082P02AtanRatio) = N3.frac (34965154267) 1099511627776 := root129_rdn_cert (34965154267 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P02AtanDown = N3.frac (34965154267) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34965154267 : Int) * 1099511627776 = (34965154267 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G034082P02AtanRatio) = q11EdgeS000G034082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G034082P02AtanUp_exact : rup q11EdgeS000G034082P02AtanRatio = q11EdgeS000G034082P02AtanUp := by
  have hBridge1 : q11EdgeS000G034082P02AtanRatio = N3.frac (75762777925000000000) (2382430652041418409821) := rfl
  have hInt2 : 0 < (2382430652041418409821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34965154268 : Int)-1) * 2382430652041418409821 < (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2090756471914907143792 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 ≤ (34965154268 : Int) * 2382430652041418409821 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291674180126511266028 rfl
  have hBridge5 : (rup q11EdgeS000G034082P02AtanRatio) = N3.frac (34965154268) 1099511627776 := root129_rup_cert (34965154268 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P02AtanUp = N3.frac (8741288567) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34965154268 : Int) * 274877906944 = (8741288567 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G034082P02AtanRatio) = q11EdgeS000G034082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G034082P02AtanH0 : Rat := ((8944481516361937025870664941960944622088801717541884095292655419844947731983976954395848604668017904381122835575103280758493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G034082P02AtanH1 : Rat := ((2465569171427006891268005870775837206677957659304798344270183323065415982787525991971690003240815323 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G034082P02AtanH2 : Rat := ((1223541256674169530756567215254700749113397378826951213824721028148612336813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G034082P02AtanH3 : Rat := ((144574951276876571224771855391064819767741258115919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G034082P02AtanH4 : Rat := ((13287180957644684947002335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G034082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P02AtanP1 : Rat := ((1222562012915108307289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G034082P02AtanP2 : Rat := ((1494657875423041451551731425005338850529521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G034082P02AtanP3 : Rat := ((1827311940796612746523037790555740622598921942452190943633978569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G034082P02AtanP4 : Rat := ((2234002164564120099205416758269399186472312990743533212570999755119826566662092489441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G034082P02AtanP5 : Rat := ((2731206183166219710788447875775925991004457734836863348573544957149802270067597918802477692147113615835449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G034082P02AtanP6 : Rat := ((3339068928977883567190072747430425807902419130355747305781035678256857147159507480980778920978086448968309979317729959951287761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G034082P02AtanH6_exact : hsum (-q11EdgeS000G034082P02AtanDown ^ 2) 6 0 = q11EdgeS000G034082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G034082P02AtanDown = N3.frac (34965154267) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34965154267 : Int) * (34965154267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1222562012915108307289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P02AtanDown ^ 2) = (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) := pow_two q11EdgeS000G034082P02AtanDown
  have hBridge8 : (q11EdgeS000G034082P02AtanDown ^ 2) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P02AtanDown ^ 2)) = N3.frac (-1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G034082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G034082P02AtanH5_exact : hsum (-q11EdgeS000G034082P02AtanDown ^ 2) 5 1 = q11EdgeS000G034082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G034082P02AtanDown = N3.frac (34965154267) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34965154267 : Int) * (34965154267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1222562012915108307289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P02AtanDown ^ 2) = (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) := pow_two q11EdgeS000G034082P02AtanDown
  have hBridge8 : (q11EdgeS000G034082P02AtanDown ^ 2) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P02AtanDown ^ 2)) = N3.frac (-1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1222562012915108307289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH6)) = q11EdgeS000G034082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P02AtanDown ^ 2) 5 0 q11EdgeS000G034082P02AtanH6 q11EdgeS000G034082P02AtanH5 q11EdgeS000G034082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c4ade69294c0ee37 : q11EdgeS000G034082P02AtanH4 = N3.frac (13287180957644684947002335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G034082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P02AtanH4_exact : hsum (-q11EdgeS000G034082P02AtanDown ^ 2) 4 2 = q11EdgeS000G034082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G034082P02AtanDown = N3.frac (34965154267) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34965154267 : Int) * (34965154267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1222562012915108307289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P02AtanDown ^ 2) = (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) := pow_two q11EdgeS000G034082P02AtanDown
  have hBridge8 : (q11EdgeS000G034082P02AtanDown ^ 2) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P02AtanDown ^ 2)) = N3.frac (-1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P02AtanH4 = N3.frac (13287180957644684947002335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c4ade69294c0ee37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1222562012915108307289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1222562012915108307289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH5) = N3.frac (-1222562012915108307289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1222562012915108307289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287180957644684947002335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH5)) = N3.frac (13287180957644684947002335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287180957644684947002335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287180957644684947002335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH5)) = q11EdgeS000G034082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P02AtanDown ^ 2) 4 1 q11EdgeS000G034082P02AtanH5 q11EdgeS000G034082P02AtanH4 q11EdgeS000G034082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_917b3f23c3451531 : q11EdgeS000G034082P02AtanH3 = N3.frac (144574951276876571224771855391064819767741258115919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G034082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P02AtanH3_exact : hsum (-q11EdgeS000G034082P02AtanDown ^ 2) 3 3 = q11EdgeS000G034082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G034082P02AtanDown = N3.frac (34965154267) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34965154267 : Int) * (34965154267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1222562012915108307289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P02AtanDown ^ 2) = (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) := pow_two q11EdgeS000G034082P02AtanDown
  have hBridge8 : (q11EdgeS000G034082P02AtanDown ^ 2) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P02AtanDown ^ 2)) = N3.frac (-1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P02AtanH3 = N3.frac (144574951276876571224771855391064819767741258115919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_917b3f23c3451531
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P02AtanH4 = N3.frac (13287180957644684947002335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c4ade69294c0ee37
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1222562012915108307289 : Int) * (13287180957644684947002335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-16244402697545382484706149692457025456580519815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH4) = N3.frac (-16244402697545382484706149692457025456580519815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-16244402697545382484706149692457025456580519815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144574951276876571224771855391064819767741258115919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH4)) = N3.frac (144574951276876571224771855391064819767741258115919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144574951276876571224771855391064819767741258115919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144574951276876571224771855391064819767741258115919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH4)) = q11EdgeS000G034082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P02AtanDown ^ 2) 3 2 q11EdgeS000G034082P02AtanH4 q11EdgeS000G034082P02AtanH3 q11EdgeS000G034082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7f3a51c1ecdaf8f8 : q11EdgeS000G034082P02AtanH2 = N3.frac (1223541256674169530756567215254700749113397378826951213824721028148612336813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G034082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P02AtanH2_exact : hsum (-q11EdgeS000G034082P02AtanDown ^ 2) 2 4 = q11EdgeS000G034082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G034082P02AtanDown = N3.frac (34965154267) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34965154267 : Int) * (34965154267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1222562012915108307289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P02AtanDown ^ 2) = (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) := pow_two q11EdgeS000G034082P02AtanDown
  have hBridge8 : (q11EdgeS000G034082P02AtanDown ^ 2) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P02AtanDown ^ 2)) = N3.frac (-1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P02AtanH2 = N3.frac (1223541256674169530756567215254700749113397378826951213824721028148612336813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f3a51c1ecdaf8f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P02AtanH3 = N3.frac (144574951276876571224771855391064819767741258115919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_917b3f23c3451531
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1222562012915108307289 : Int) * (144574951276876571224771855391064819767741258115919 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-176751843450161928931590552028356471009792341570544830710413869434633591 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH3) = N3.frac (-176751843450161928931590552028356471009792341570544830710413869434633591) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-176751843450161928931590552028356471009792341570544830710413869434633591 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223541256674169530756567215254700749113397378826951213824721028148612336813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH3)) = N3.frac (1223541256674169530756567215254700749113397378826951213824721028148612336813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223541256674169530756567215254700749113397378826951213824721028148612336813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223541256674169530756567215254700749113397378826951213824721028148612336813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH3)) = q11EdgeS000G034082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P02AtanDown ^ 2) 2 3 q11EdgeS000G034082P02AtanH3 q11EdgeS000G034082P02AtanH2 q11EdgeS000G034082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f1799be704d0bbe4 : q11EdgeS000G034082P02AtanH1 = N3.frac (2465569171427006891268005870775837206677957659304798344270183323065415982787525991971690003240815323) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G034082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P02AtanH1_exact : hsum (-q11EdgeS000G034082P02AtanDown ^ 2) 1 5 = q11EdgeS000G034082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G034082P02AtanDown = N3.frac (34965154267) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34965154267 : Int) * (34965154267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1222562012915108307289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P02AtanDown ^ 2) = (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) := pow_two q11EdgeS000G034082P02AtanDown
  have hBridge8 : (q11EdgeS000G034082P02AtanDown ^ 2) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P02AtanDown ^ 2)) = N3.frac (-1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P02AtanH1 = N3.frac (2465569171427006891268005870775837206677957659304798344270183323065415982787525991971690003240815323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f1799be704d0bbe4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P02AtanH2 = N3.frac (1223541256674169530756567215254700749113397378826951213824721028148612336813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f3a51c1ecdaf8f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1222562012915108307289 : Int) * (1223541256674169530756567215254700749113397378826951213824721028148612336813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1495855061644253898244199849995485688166064017135605018649733969247800489113843304831207170929957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH2) = N3.frac (-1495855061644253898244199849995485688166064017135605018649733969247800489113843304831207170929957) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1495855061644253898244199849995485688166064017135605018649733969247800489113843304831207170929957 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465569171427006891268005870775837206677957659304798344270183323065415982787525991971690003240815323 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH2)) = N3.frac (2465569171427006891268005870775837206677957659304798344270183323065415982787525991971690003240815323) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465569171427006891268005870775837206677957659304798344270183323065415982787525991971690003240815323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465569171427006891268005870775837206677957659304798344270183323065415982787525991971690003240815323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH2)) = q11EdgeS000G034082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P02AtanDown ^ 2) 1 4 q11EdgeS000G034082P02AtanH2 q11EdgeS000G034082P02AtanH1 q11EdgeS000G034082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_af071f43c15165c9 : q11EdgeS000G034082P02AtanH0 = N3.frac (8944481516361937025870664941960944622088801717541884095292655419844947731983976954395848604668017904381122835575103280758493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G034082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P02AtanH0_exact : hsum (-q11EdgeS000G034082P02AtanDown ^ 2) 0 6 = q11EdgeS000G034082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G034082P02AtanDown = N3.frac (34965154267) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34965154267 : Int) * (34965154267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1222562012915108307289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P02AtanDown ^ 2) = (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) := pow_two q11EdgeS000G034082P02AtanDown
  have hBridge8 : (q11EdgeS000G034082P02AtanDown ^ 2) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P02AtanDown ^ 2)) = N3.frac (-1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P02AtanH0 = N3.frac (8944481516361937025870664941960944622088801717541884095292655419844947731983976954395848604668017904381122835575103280758493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_af071f43c15165c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P02AtanH1 = N3.frac (2465569171427006891268005870775837206677957659304798344270183323065415982787525991971690003240815323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f1799be704d0bbe4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1222562012915108307289 : Int) * (2465569171427006891268005870775837206677957659304798344270183323065415982787525991971690003240815323 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3014311209201237287094989029491522463628854611375376665579250568396278304377784995872544447659681544281655310466783789347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH1) = N3.frac (-3014311209201237287094989029491522463628854611375376665579250568396278304377784995872544447659681544281655310466783789347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3014311209201237287094989029491522463628854611375376665579250568396278304377784995872544447659681544281655310466783789347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944481516361937025870664941960944622088801717541884095292655419844947731983976954395848604668017904381122835575103280758493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH1)) = N3.frac (8944481516361937025870664941960944622088801717541884095292655419844947731983976954395848604668017904381122835575103280758493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944481516361937025870664941960944622088801717541884095292655419844947731983976954395848604668017904381122835575103280758493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944481516361937025870664941960944622088801717541884095292655419844947731983976954395848604668017904381122835575103280758493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P02AtanDown ^ 2)) * q11EdgeS000G034082P02AtanH1)) = q11EdgeS000G034082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P02AtanDown ^ 2) 0 5 q11EdgeS000G034082P02AtanH1 q11EdgeS000G034082P02AtanH0 q11EdgeS000G034082P02AtanH1_exact hBridge33
theorem q11EdgeS000G034082P02AtanP0_exact : (q11EdgeS000G034082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G034082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b69e6f3e26f21842 : q11EdgeS000G034082P02AtanP1 = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G034082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P02AtanP1_exact : (q11EdgeS000G034082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G034082P02AtanP1 = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b69e6f3e26f21842
  have hBridge2 : q11EdgeS000G034082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P02AtanDown = N3.frac (34965154267) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34965154267 : Int) * (34965154267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1222562012915108307289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P02AtanDown ^ 2) = (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) := pow_two q11EdgeS000G034082P02AtanDown
  have hBridge10 : (q11EdgeS000G034082P02AtanDown ^ 2) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1222562012915108307289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1222562012915108307289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P02AtanP0 * (q11EdgeS000G034082P02AtanDown ^ 2)) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1222562012915108307289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1222562012915108307289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P02AtanP0 * (q11EdgeS000G034082P02AtanDown ^ 2)) = q11EdgeS000G034082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P02AtanDown ^ 2) 0 q11EdgeS000G034082P02AtanP0 q11EdgeS000G034082P02AtanP1 q11EdgeS000G034082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d91d47d2415a468d : q11EdgeS000G034082P02AtanP2 = N3.frac (1494657875423041451551731425005338850529521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G034082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P02AtanP2_exact : (q11EdgeS000G034082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G034082P02AtanP2 = N3.frac (1494657875423041451551731425005338850529521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d91d47d2415a468d
  have hBridge2 : q11EdgeS000G034082P02AtanP1 = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b69e6f3e26f21842
  have hBridge3 : q11EdgeS000G034082P02AtanDown = N3.frac (34965154267) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34965154267 : Int) * (34965154267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1222562012915108307289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P02AtanDown ^ 2) = (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) := pow_two q11EdgeS000G034082P02AtanDown
  have hBridge10 : (q11EdgeS000G034082P02AtanDown ^ 2) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1222562012915108307289 : Int) * (1222562012915108307289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1494657875423041451551731425005338850529521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P02AtanP1 * (q11EdgeS000G034082P02AtanDown ^ 2)) = N3.frac (1494657875423041451551731425005338850529521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1494657875423041451551731425005338850529521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1494657875423041451551731425005338850529521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P02AtanP1 * (q11EdgeS000G034082P02AtanDown ^ 2)) = q11EdgeS000G034082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P02AtanDown ^ 2) 1 q11EdgeS000G034082P02AtanP1 q11EdgeS000G034082P02AtanP2 q11EdgeS000G034082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8d926b811e32153c : q11EdgeS000G034082P02AtanP3 = N3.frac (1827311940796612746523037790555740622598921942452190943633978569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G034082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P02AtanP3_exact : (q11EdgeS000G034082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G034082P02AtanP3 = N3.frac (1827311940796612746523037790555740622598921942452190943633978569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d926b811e32153c
  have hBridge2 : q11EdgeS000G034082P02AtanP2 = N3.frac (1494657875423041451551731425005338850529521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d91d47d2415a468d
  have hBridge3 : q11EdgeS000G034082P02AtanDown = N3.frac (34965154267) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34965154267 : Int) * (34965154267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1222562012915108307289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P02AtanDown ^ 2) = (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) := pow_two q11EdgeS000G034082P02AtanDown
  have hBridge10 : (q11EdgeS000G034082P02AtanDown ^ 2) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1494657875423041451551731425005338850529521 : Int) * (1222562012915108307289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1827311940796612746523037790555740622598921942452190943633978569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P02AtanP2 * (q11EdgeS000G034082P02AtanDown ^ 2)) = N3.frac (1827311940796612746523037790555740622598921942452190943633978569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1827311940796612746523037790555740622598921942452190943633978569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1827311940796612746523037790555740622598921942452190943633978569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P02AtanP2 * (q11EdgeS000G034082P02AtanDown ^ 2)) = q11EdgeS000G034082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P02AtanDown ^ 2) 2 q11EdgeS000G034082P02AtanP2 q11EdgeS000G034082P02AtanP3 q11EdgeS000G034082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3ed4daf3c944665b : q11EdgeS000G034082P02AtanP4 = N3.frac (2234002164564120099205416758269399186472312990743533212570999755119826566662092489441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G034082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P02AtanP4_exact : (q11EdgeS000G034082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G034082P02AtanP4 = N3.frac (2234002164564120099205416758269399186472312990743533212570999755119826566662092489441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ed4daf3c944665b
  have hBridge2 : q11EdgeS000G034082P02AtanP3 = N3.frac (1827311940796612746523037790555740622598921942452190943633978569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d926b811e32153c
  have hBridge3 : q11EdgeS000G034082P02AtanDown = N3.frac (34965154267) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34965154267 : Int) * (34965154267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1222562012915108307289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P02AtanDown ^ 2) = (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) := pow_two q11EdgeS000G034082P02AtanDown
  have hBridge10 : (q11EdgeS000G034082P02AtanDown ^ 2) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1827311940796612746523037790555740622598921942452190943633978569 : Int) * (1222562012915108307289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2234002164564120099205416758269399186472312990743533212570999755119826566662092489441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P02AtanP3 * (q11EdgeS000G034082P02AtanDown ^ 2)) = N3.frac (2234002164564120099205416758269399186472312990743533212570999755119826566662092489441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2234002164564120099205416758269399186472312990743533212570999755119826566662092489441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2234002164564120099205416758269399186472312990743533212570999755119826566662092489441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P02AtanP3 * (q11EdgeS000G034082P02AtanDown ^ 2)) = q11EdgeS000G034082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P02AtanDown ^ 2) 3 q11EdgeS000G034082P02AtanP3 q11EdgeS000G034082P02AtanP4 q11EdgeS000G034082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2fda9816704fd543 : q11EdgeS000G034082P02AtanP5 = N3.frac (2731206183166219710788447875775925991004457734836863348573544957149802270067597918802477692147113615835449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G034082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P02AtanP5_exact : (q11EdgeS000G034082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G034082P02AtanP5 = N3.frac (2731206183166219710788447875775925991004457734836863348573544957149802270067597918802477692147113615835449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2fda9816704fd543
  have hBridge2 : q11EdgeS000G034082P02AtanP4 = N3.frac (2234002164564120099205416758269399186472312990743533212570999755119826566662092489441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ed4daf3c944665b
  have hBridge3 : q11EdgeS000G034082P02AtanDown = N3.frac (34965154267) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34965154267 : Int) * (34965154267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1222562012915108307289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P02AtanDown ^ 2) = (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) := pow_two q11EdgeS000G034082P02AtanDown
  have hBridge10 : (q11EdgeS000G034082P02AtanDown ^ 2) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2234002164564120099205416758269399186472312990743533212570999755119826566662092489441 : Int) * (1222562012915108307289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2731206183166219710788447875775925991004457734836863348573544957149802270067597918802477692147113615835449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P02AtanP4 * (q11EdgeS000G034082P02AtanDown ^ 2)) = N3.frac (2731206183166219710788447875775925991004457734836863348573544957149802270067597918802477692147113615835449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2731206183166219710788447875775925991004457734836863348573544957149802270067597918802477692147113615835449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2731206183166219710788447875775925991004457734836863348573544957149802270067597918802477692147113615835449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P02AtanP4 * (q11EdgeS000G034082P02AtanDown ^ 2)) = q11EdgeS000G034082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P02AtanDown ^ 2) 4 q11EdgeS000G034082P02AtanP4 q11EdgeS000G034082P02AtanP5 q11EdgeS000G034082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1e7057e565a0df5d : q11EdgeS000G034082P02AtanP6 = N3.frac (3339068928977883567190072747430425807902419130355747305781035678256857147159507480980778920978086448968309979317729959951287761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G034082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P02AtanP6_exact : (q11EdgeS000G034082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G034082P02AtanP6 = N3.frac (3339068928977883567190072747430425807902419130355747305781035678256857147159507480980778920978086448968309979317729959951287761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1e7057e565a0df5d
  have hBridge2 : q11EdgeS000G034082P02AtanP5 = N3.frac (2731206183166219710788447875775925991004457734836863348573544957149802270067597918802477692147113615835449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2fda9816704fd543
  have hBridge3 : q11EdgeS000G034082P02AtanDown = N3.frac (34965154267) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34965154267 : Int) * (34965154267 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1222562012915108307289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P02AtanDown ^ 2) = (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanDown) := pow_two q11EdgeS000G034082P02AtanDown
  have hBridge10 : (q11EdgeS000G034082P02AtanDown ^ 2) = N3.frac (1222562012915108307289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2731206183166219710788447875775925991004457734836863348573544957149802270067597918802477692147113615835449 : Int) * (1222562012915108307289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3339068928977883567190072747430425807902419130355747305781035678256857147159507480980778920978086448968309979317729959951287761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P02AtanP5 * (q11EdgeS000G034082P02AtanDown ^ 2)) = N3.frac (3339068928977883567190072747430425807902419130355747305781035678256857147159507480980778920978086448968309979317729959951287761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3339068928977883567190072747430425807902419130355747305781035678256857147159507480980778920978086448968309979317729959951287761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3339068928977883567190072747430425807902419130355747305781035678256857147159507480980778920978086448968309979317729959951287761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P02AtanP5 * (q11EdgeS000G034082P02AtanDown ^ 2)) = q11EdgeS000G034082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P02AtanDown ^ 2) 5 q11EdgeS000G034082P02AtanP5 q11EdgeS000G034082P02AtanP6 q11EdgeS000G034082P02AtanP5_exact hBridge19
def q11EdgeS000G034082P02AtanSeries : QI := ⟨((4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773 : Rat) / (45045 * 2 ^ 520)), ((4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G034082P02AtanShifted : QI := ⟨((4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773 : Rat) / (45045 * 2 ^ 520)), ((4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G034082P02AtanPositive : QI := ⟨((4538526229565215826449727711725569184123502703937141347315148242870499522849438524584588714942797487946293836657663339966963699960149386223460549937794256473396023405657718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4538526229567897924171421337057798024399479476102826248456126957294160313627009523211807199812939712660283188353129556626932916677740867315412575993705338417006662839727030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G034082P02AtanValue : QI := ⟨((1692155451279 : Rat) / 1099511627776), ((1692155451281 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fbe89d4467487977 : q11EdgeS000G034082P02AtanSeries.lo = N3.frac (4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7f65fc59d50cf97 : q11EdgeS000G034082P02AtanSeries.hi = N3.frac (4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P02AtanSeries_exact : atser q11EdgeS000G034082P02AtanRatio = q11EdgeS000G034082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G034082P02AtanRatio q11EdgeS000G034082P02AtanDown q11EdgeS000G034082P02AtanUp q11EdgeS000G034082P02AtanH0 q11EdgeS000G034082P02AtanP6 q11EdgeS000G034082P02AtanSeries
    q11EdgeS000G034082P02AtanDown_exact q11EdgeS000G034082P02AtanUp_exact q11EdgeS000G034082P02AtanH0_exact q11EdgeS000G034082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P02AtanDown = N3.frac (34965154267) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G034082P02AtanUp = N3.frac (8741288567) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G034082P02AtanH0 = N3.frac (8944481516361937025870664941960944622088801717541884095292655419844947731983976954395848604668017904381122835575103280758493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_af071f43c15165c9
  have hBridge7 : q11EdgeS000G034082P02AtanP6 = N3.frac (3339068928977883567190072747430425807902419130355747305781035678256857147159507480980778920978086448968309979317729959951287761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1e7057e565a0df5d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34965154267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34965154267 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G034082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (34965154267 : Int) * (8944481516361937025870664941960944622088801717541884095292655419844947731983976954395848604668017904381122835575103280758493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (312745176057925212716506969685533030200378967827026537425741425266952250669371524182623670246593942347804015108559961876178520515439631 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanH0) = N3.frac (312745176057925212716506969685533030200378967827026537425741425266952250669371524182623670246593942347804015108559961876178520515439631) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34965154267 : Int) * (3339068928977883567190072747430425807902419130355747305781035678256857147159507480980778920978086448968309979317729959951287761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (116751060209858165557965153324857366222806192575380687136703533413281987801013699928233503433820595214639181421120007457944508368674026187 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanP6) = N3.frac (116751060209858165557965153324857366222806192575380687136703533413281987801013699928233503433820595214639181421120007457944508368674026187) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (116751060209858165557965153324857366222806192575380687136703533413281987801013699928233503433820595214639181421120007457944508368674026187 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (116751060209858165557965153324857366222806192575380687136703533413281987801013699928233503433820595214639181421120007457944508368674026187 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanP6) / (13 : Rat)) = N3.frac (116751060209858165557965153324857366222806192575380687136703533413281987801013699928233503433820595214639181421120007457944508368674026187) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((312745176057925212716506969685533030200378967827026537425741425266952250669371524182623670246593942347804015108559961876178520515439631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (116751060209858165557965153324857366222806192575380687136703533413281987801013699928233503433820595214639181421120007457944508368674026187 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanH0) - ((q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanP6) / (13 : Rat))) = N3.frac (4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((312745176057925212716506969685533030200378967827026537425741425266952250669371524182623670246593942347804015108559961876178520515439631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (116751060209858165557965153324857366222806192575380687136703533413281987801013699928233503433820595214639181421120007457944508368674026187 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4915114337852533603216887396745774835942037682592796350184604588431365941848809813141594741802310670273791095777053940670694904500034822238950426672232081931683 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanH0) + ((q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanP6) / (13 : Rat))) = N3.frac (4915114337852533603216887396745774835942037682592796350184604588431365941848809813141594741802310670273791095777053940670694904500034822238950426672232081931683) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8741288567 : Int) * 1099511627776 - (34965154267 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G034082P02AtanUp - q11EdgeS000G034082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4915114337852533603216887396745774835942037682592796350184604588431365941848809813141594741802310670273791095777053940670694904500034822238950426672232081931683 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanH0) + ((q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P02AtanUp - q11EdgeS000G034082P02AtanDown)) = N3.frac (4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G034082P02AtanSeries.lo = N3.frac (4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbe89d4467487977
  have hBridge52 : q11EdgeS000G034082P02AtanSeries.hi = N3.frac (4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7f65fc59d50cf97
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanH0) - ((q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanP6) / (13 : Rat))) = q11EdgeS000G034082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanH0) + ((q11EdgeS000G034082P02AtanDown * q11EdgeS000G034082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P02AtanUp - q11EdgeS000G034082P02AtanDown)) = q11EdgeS000G034082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9c5fdfcadaa73a5d : q11EdgeS000G034082P02AtanShifted.lo = N3.frac (4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_246bd93641fd0950 : q11EdgeS000G034082P02AtanShifted.hi = N3.frac (4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P02AtanShifted_exact : atanS q11EdgeS000G034082P02AtanReduced = q11EdgeS000G034082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G034082P02AtanReduced q11EdgeS000G034082P02AtanRatio q11EdgeS000G034082P02AtanIndex q11EdgeS000G034082P02AtanSeries q11EdgeS000G034082P02AtanShifted
    q11EdgeS000G034082P02AtanIndex_exact q11EdgeS000G034082P02AtanRatio_exact q11EdgeS000G034082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P02AtanSeries.lo = N3.frac (4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbe89d4467487977
  have hBridge5 : q11EdgeS000G034082P02AtanSeries.hi = N3.frac (4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7f65fc59d50cf97
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G034082P02AtanSeries.lo) = N3.frac (4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G034082P02AtanSeries.hi) = N3.frac (4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G034082P02AtanShifted.lo = N3.frac (4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c5fdfcadaa73a5d
  have hBridge17 : q11EdgeS000G034082P02AtanShifted.hi = N3.frac (4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_246bd93641fd0950
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G034082P02AtanSeries.lo) = q11EdgeS000G034082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G034082P02AtanSeries.hi) = q11EdgeS000G034082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G034082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5fdbc96eb5affdac : q11EdgeS000G034082P02AtanPositive.lo = N3.frac (4538526229565215826449727711725569184123502703937141347315148242870499522849438524584588714942797487946293836657663339966963699960149386223460549937794256473396023405657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98f7a492d6f7ad34 : q11EdgeS000G034082P02AtanPositive.hi = N3.frac (4538526229567897924171421337057798024399479476102826248456126957294160313627009523211807199812939712660283188353129556626932916677740867315412575993705338417006662839727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P02AtanPositive_exact : atanP q11EdgeS000G034082P02AtanMagnitude = q11EdgeS000G034082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G034082P02AtanMagnitude q11EdgeS000G034082P02AtanReduced q11EdgeS000G034082P02AtanShifted q11EdgeS000G034082P02AtanPositive
    q11EdgeS000G034082P02AtanReduced_exact q11EdgeS000G034082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P02AtanMagnitude = N3.frac (2382430652041418409821) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (1 : Int) * 75762777925000000000 < (2382430652041418409821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2306667874116418409820 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G034082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G034082P02AtanShifted.lo = N3.frac (4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c5fdfcadaa73a5d
  have hBridge24 : q11EdgeS000G034082P02AtanShifted.hi = N3.frac (4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_246bd93641fd0950
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4915114337993152766665871266808358883158070858835241953520948213921816667095134683116731084160629858686286091617948344783058665828360276303423967483853922909603 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4538526229565215826449727711725569184123502703937141347315148242870499522849438524584588714942797487946293836657663339966963699960149386223460549937794256473396023405657718057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P02AtanShifted.hi) = N3.frac (4538526229565215826449727711725569184123502703937141347315148242870499522849438524584588714942797487946293836657663339966963699960149386223460549937794256473396023405657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4915114337852533602407802549491457748625339170051534802260557673883977779991454326587550566341285729771132916980677215833245377251673170555394983677321080455773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4538526229567897924171421337057798024399479476102826248456126957294160313627009523211807199812939712660283188353129556626932916677740867315412575993705338417006662839727030999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P02AtanShifted.lo) = N3.frac (4538526229567897924171421337057798024399479476102826248456126957294160313627009523211807199812939712660283188353129556626932916677740867315412575993705338417006662839727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G034082P02AtanPositive.lo = N3.frac (4538526229565215826449727711725569184123502703937141347315148242870499522849438524584588714942797487946293836657663339966963699960149386223460549937794256473396023405657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5fdbc96eb5affdac
  have hBridge46 : q11EdgeS000G034082P02AtanPositive.hi = N3.frac (4538526229567897924171421337057798024399479476102826248456126957294160313627009523211807199812939712660283188353129556626932916677740867315412575993705338417006662839727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98f7a492d6f7ad34
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4538526229565215826449727711725569184123502703937141347315148242870499522849438524584588714942797487946293836657663339966963699960149386223460549937794256473396023405657718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4538526229565215826449727711725569184123502703937141347315148242870499522849438524584588714942797487946293836657663339966963699960149386223460549937794256473396023405657718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P02AtanShifted.hi) = q11EdgeS000G034082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4538526229567897924171421337057798024399479476102826248456126957294160313627009523211807199812939712660283188353129556626932916677740867315412575993705338417006662839727030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4538526229567897924171421337057798024399479476102826248456126957294160313627009523211807199812939712660283188353129556626932916677740867315412575993705338417006662839727030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P02AtanShifted.lo) = q11EdgeS000G034082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G034082P02AtanValue_exact : atanI q11EdgeS000G034082P02AtanArgument = q11EdgeS000G034082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G034082P02AtanArgument q11EdgeS000G034082P02AtanMagnitude q11EdgeS000G034082P02AtanPositive q11EdgeS000G034082P02AtanValue
    q11EdgeS000G034082P02AtanMagnitude_exact q11EdgeS000G034082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P02AtanArgument = N3.frac (2382430652041418409821) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (0 : Int) * 75762777925000000000 ≤ (2382430652041418409821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382430652041418409821 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G034082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P02AtanPositive.lo = N3.frac (4538526229565215826449727711725569184123502703937141347315148242870499522849438524584588714942797487946293836657663339966963699960149386223460549937794256473396023405657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5fdbc96eb5affdac
  have hBridge10 : q11EdgeS000G034082P02AtanPositive.hi = N3.frac (4538526229567897924171421337057798024399479476102826248456126957294160313627009523211807199812939712660283188353129556626932916677740867315412575993705338417006662839727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98f7a492d6f7ad34
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692155451279 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4538526229565215826449727711725569184123502703937141347315148242870499522849438524584588714942797487946293836657663339966963699960149386223460549937794256473396023405657718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2894589476705200773365155848320809927119903790367076757036525830554152701168146027327125382721738209799296663348350279879144018544442373699225288079162619840112748749737951232 rfl
  have hInt13 : (4538526229565215826449727711725569184123502703937141347315148242870499522849438524584588714942797487946293836657663339966963699960149386223460549937794256473396023405657718057 : Int) * 1099511627776 < ((1692155451279 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 54408121948433437329726749551174149112069028913120311808971362963654236012825279167212643454668845377937150382168588093059807877745776902518382426106218559887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G034082P02AtanPositive.lo) = N3.frac (1692155451279) 1099511627776 := root129_rdn_cert (1692155451279 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692155451281 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4538526229567897924171421337057798024399479476102826248456126957294160313627009523211807199812939712660283188353129556626932916677740867315412575993705338417006662839727030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2894589509885225579271874216420755683146425394510025641918154393750803216010032439599292832453739276035068168636874783117661261725152325133440512110549788345878453218101428223 rfl
  have hInt17 : (4538526229567897924171421337057798024399479476102826248456126957294160313627009523211807199812939712660283188353129556626932916677740867315412575993705338417006662839727030999 : Int) * 1099511627776 ≤ (1692155451281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 54408088768408631423008381451228393085547424770171426927342799767003721170938866895045193722667779142165645093644084854542564697035825468303158394719050054121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G034082P02AtanPositive.hi) = N3.frac (1692155451281) 1099511627776 := root129_rup_cert (1692155451281 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G034082P02AtanValue.lo = N3.frac (1692155451279) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G034082P02AtanValue.hi = N3.frac (1692155451281) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692155451279 : Int) * 1099511627776 = (1692155451279 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G034082P02AtanPositive.lo) = q11EdgeS000G034082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692155451281 : Int) * 1099511627776 = (1692155451281 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G034082P02AtanPositive.hi) = q11EdgeS000G034082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G034082P02 : EV := ⟨⟨((-641384828715 : Rat) / 1099511627776), ((-80173103589 : Rat) / 137438953472)⟩, ⟨((1417892386777 : Rat) / 2199023255552), ((1417892386779 : Rat) / 2199023255552)⟩, ⟨((1692155451279 : Rat) / 1099511627776), ((1692155451281 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G034082P02AtU_exact : edge q11EdgeS000G034082P02U q11EdgeS000G034082Y = q11EdgeS000G034082P02 := by
  refine q11Edge082_exact q11EdgeS000G034082P02U q11EdgeS000G034082Y q11EdgeS000G034082P02LogArgument q11EdgeS000G034082P02AtanArgument q11EdgeS000G034082P02LogValue q11EdgeS000G034082P02AtanValue q11EdgeS000G034082P02
    q11EdgeS000G034082P02LogArgument_exact q11EdgeS000G034082P02AtanArgument_exact q11EdgeS000G034082P02LogValue_exact q11EdgeS000G034082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P02U = N3.frac (2382430652041418409821) (1250875650505354645000) := rfl
  have hBridge5 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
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
  have hInt17 : 0 < (1250875650505354645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250875650505354644999 rfl
  have hInt18 : (0 : Int) * 1250875650505354645000 ≤ (2382430652041418409821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382430652041418409821 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G034082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250175130101070929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250175130101070928 rfl
  have hInt22 : (0 : Int) * 250175130101070929 ≤ (15152555585000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15152555585000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G034082P02LogValue.lo = N3.frac (1417892386777) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G034082P02LogValue.hi = N3.frac (1417892386779) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1417892386777 : Int) * (2199023255552 : Int) = (1417892386777 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P02LogValue.lo) = N3.frac (1417892386777) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1417892386779 : Int) * (2199023255552 : Int) = (1417892386779 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P02LogValue.hi) = N3.frac (1417892386779) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G034082P02AtanValue.lo = N3.frac (1692155451279) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G034082P02AtanValue.hi = N3.frac (1692155451281) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1417892386777 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-781130868775 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P02LogValue.lo) - (1 : Rat)) = N3.frac (-781130868775) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110028185810600429018249009561600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2382430652041418409821 : Int) * (-781130868775 : Int) * (110028185810600429018249009561600 : Int) = (-74439605001012115589870268889571 : Int) * 1250875650505354645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P02LogValue.lo) - (1 : Rat))) = N3.frac (-74439605001012115589870268889571) (110028185810600429018249009561600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15152555585000000 : Int) * (1692155451279 : Int) * (4297976008226579258525351936 : Int) = (400632492718215731925234375 : Int) * 250175130101070929 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G034082Y * q11EdgeS000G034082P02AtanValue.lo) = N3.frac (400632492718215731925234375) (4297976008226579258525351936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110028185810600429018249009561600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110028185810600429018249009561600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-74439605001012115589870268889571 : Int) * 4297976008226579258525351936 + (400632492718215731925234375 : Int) * 110028185810600429018249009561600) * (110028185810600429018249009561600 : Int) = (-64183413187425792852584268889571 : Int) * 110028185810600429018249009561600 * 4297976008226579258525351936 := rfl
  have hBridge57 : ((q11EdgeS000G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P02AtanValue.lo)) = N3.frac (-64183413187425792852584268889571) (110028185810600429018249009561600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1417892386779 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-781130868773 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P02LogValue.hi) - (1 : Rat)) = N3.frac (-781130868773) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2382430652041418409821 : Int) * (-781130868773 : Int) * (2750704645265010725456225239040000 : Int) = (-1860990125020538028442673885419633 : Int) * 1250875650505354645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1860990125020538028442673885419633) (2750704645265010725456225239040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15152555585000000 : Int) * (1692155451281 : Int) * (4297976008226579258525351936 : Int) = (400632492718689249287265625 : Int) * 250175130101070929 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G034082Y * q11EdgeS000G034082P02AtanValue.hi) = N3.frac (400632492718689249287265625) (4297976008226579258525351936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1860990125020538028442673885419633 : Int) * 4297976008226579258525351936 + (400632492718689249287265625 : Int) * 2750704645265010725456225239040000) * (2750704645265010725456225239040000 : Int) = (-1604585329680576908898823885419633 : Int) * 2750704645265010725456225239040000 * 4297976008226579258525351936 := rfl
  have hBridge77 : ((q11EdgeS000G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P02AtanValue.hi)) = N3.frac (-1604585329680576908898823885419633) (2750704645265010725456225239040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110028185810600429018249009561600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-641384828715 : Int) * 110028185810600429018249009561600 ≤ (-64183413187425792852584268889571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28031522622840711902127041019904 rfl
  have hInt80 : (-64183413187425792852584268889571 : Int) * 1099511627776 < ((-641384828715 : Int)+1) * 110028185810600429018249009561600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81996663187759717116121968541695 rfl
  have hBridge81 : (rdn ((q11EdgeS000G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P02AtanValue.lo))) = N3.frac (-641384828715) 1099511627776 := root129_rdn_cert (-641384828715 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2750704645265010725456225239040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-641384828712 : Int)-1) * 2750704645265010725456225239040000 < (-1604585329680576908898823885419633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771607404744583771528287896993791 rfl
  have hInt84 : (-1604585329680576908898823885419633 : Int) * 1099511627776 ≤ (-641384828712 : Int) * 2750704645265010725456225239040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1979097240520426953927937342046208 rfl
  have hBridge85 : (rup ((q11EdgeS000G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P02AtanValue.hi))) = N3.frac (-641384828712) 1099511627776 := root129_rup_cert (-641384828712 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G034082P02.g.lo = N3.frac (-641384828715) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-641384828715 : Int) * 1099511627776 = (-641384828715 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P02AtanValue.lo))) = q11EdgeS000G034082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G034082P02.g.hi = N3.frac (-80173103589) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-641384828712 : Int) * 137438953472 = (-80173103589 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P02AtanValue.hi))) = q11EdgeS000G034082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G034082P02.l.lo = N3.frac (1417892386777) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1417892386777 : Int) * 2199023255552 = (1417892386777 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P02LogValue.lo) = q11EdgeS000G034082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G034082P02.l.hi = N3.frac (1417892386779) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1417892386779 : Int) * 2199023255552 = (1417892386779 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P02LogValue.hi) = q11EdgeS000G034082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G034082P02.a.lo = N3.frac (1692155451279) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1692155451279 : Int) * 1099511627776 = (1692155451279 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G034082P02AtanValue.lo = q11EdgeS000G034082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G034082P02.a.hi = N3.frac (1692155451281) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1692155451281 : Int) * 1099511627776 = (1692155451281 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G034082P02AtanValue.hi = q11EdgeS000G034082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G034082P02_exact : edge (q11EdgeS000G034082X - pinnedEdge 2) q11EdgeS000G034082Y = q11EdgeS000G034082P02 := by
  rw [q11EdgeS000G034082P02U_exact]
  exact q11EdgeS000G034082P02AtU_exact

end Li2Lean.P0.Q11Data
end
