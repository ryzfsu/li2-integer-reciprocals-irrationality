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
def q11EdgeS000G034082P04U : Rat := ((2069711739415079748571 : Rat) / 1250875650505354645000)
def q11EdgeS000G034082P04LogArgument : Rat := ((4289446682791507844955050547611764576542041 : Rat) / 1564689893027194140345171817223076025000000)
def q11EdgeS000G034082P04AtanArgument : Rat := ((2069711739415079748571 : Rat) / 75762777925000000000)
theorem q11EdgeS000G034082P04U_exact : q11EdgeS000G034082X - pinnedEdge 4 = q11EdgeS000G034082P04U := by
  have hBridge1 : q11EdgeS000G034082X = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007868477294095732321 : Int) * 32 - (24 : Int) * 1250875650505354645000) * (1250875650505354645000 : Int) = (2069711739415079748571 : Int) * 1250875650505354645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G034082X - pinnedEdge 4) = N3.frac (2069711739415079748571) (1250875650505354645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G034082P04U = N3.frac (2069711739415079748571) (1250875650505354645000) := rfl
  have hInt9 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2069711739415079748571 : Int) * 1250875650505354645000 = (2069711739415079748571 : Int) * 1250875650505354645000 := rfl
  have hBridge12 : (q11EdgeS000G034082X - pinnedEdge 4) = q11EdgeS000G034082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G034082P04LogArgument_exact : q11EdgeS000G034082P04U ^ 2 + q11EdgeS000G034082Y ^ 2 = q11EdgeS000G034082P04LogArgument := by
  have hBridge1 : q11EdgeS000G034082P04U = N3.frac (2069711739415079748571) (1250875650505354645000) := rfl
  have hInt2 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2069711739415079748571 : Int) * (2069711739415079748571 : Int) * (1564689893027194140345171817223076025000000 : Int) = (4283706684272594977649425547611764576542041 : Int) * 1250875650505354645000 * 1250875650505354645000 := rfl
  have hBridge6 : (q11EdgeS000G034082P04U * q11EdgeS000G034082P04U) = N3.frac (4283706684272594977649425547611764576542041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P04U ^ 2) = (q11EdgeS000G034082P04U * q11EdgeS000G034082P04U) := pow_two q11EdgeS000G034082P04U
  have hBridge8 : (q11EdgeS000G034082P04U ^ 2) = N3.frac (4283706684272594977649425547611764576542041) (1564689893027194140345171817223076025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4283706684272594977649425547611764576542041 : Int) * 62587595721087765613806872688923041 + (229599940756514692225000000000000 : Int) * 1564689893027194140345171817223076025000000) * (1564689893027194140345171817223076025000000 : Int) = (4289446682791507844955050547611764576542041 : Int) * 1564689893027194140345171817223076025000000 * 62587595721087765613806872688923041 := rfl
  have hBridge21 : ((q11EdgeS000G034082P04U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = N3.frac (4289446682791507844955050547611764576542041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G034082P04LogArgument = N3.frac (4289446682791507844955050547611764576542041) (1564689893027194140345171817223076025000000) := rfl
  have hInt23 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4289446682791507844955050547611764576542041 : Int) * 1564689893027194140345171817223076025000000 = (4289446682791507844955050547611764576542041 : Int) * 1564689893027194140345171817223076025000000 := rfl
  have hBridge26 : ((q11EdgeS000G034082P04U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = q11EdgeS000G034082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G034082P04AtanArgument_exact : q11EdgeS000G034082P04U / q11EdgeS000G034082Y = q11EdgeS000G034082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G034082P04U = N3.frac (2069711739415079748571) (1250875650505354645000) := rfl
  have hBridge2 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15152555585000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2069711739415079748571 : Int) * 250175130101070929 * (75762777925000000000 : Int) = (2069711739415079748571 : Int) * 1250875650505354645000 * (15152555585000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G034082P04U / q11EdgeS000G034082Y) = N3.frac (2069711739415079748571) (75762777925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G034082P04AtanArgument = N3.frac (2069711739415079748571) (75762777925000000000) := rfl
  have hInt10 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2069711739415079748571 : Int) * 75762777925000000000 = (2069711739415079748571 : Int) * 75762777925000000000 := rfl
  have hBridge13 : (q11EdgeS000G034082P04U / q11EdgeS000G034082Y) = q11EdgeS000G034082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G034082P04LogK : Int := 2
def q11EdgeS000G034082P04LogDown : Rat := ((753551314779 : Rat) / 1099511627776)
def q11EdgeS000G034082P04LogUp : Rat := ((188387828695 : Rat) / 274877906944)
def q11EdgeS000G034082P04LogY : Rat := ((-345960312997 : Rat) / 1853062942555)
theorem q11EdgeS000G034082P04LogK_exact : logRed q11EdgeS000G034082P04LogArgument = q11EdgeS000G034082P04LogK := by
  have hBridge1 : q11EdgeS000G034082P04LogArgument = N3.frac (4289446682791507844955050547611764576542041) (1564689893027194140345171817223076025000000) := rfl
  have hInt2 : (1564689893027194140345171817223076025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-410155578862476158612702744242370937684439 : Int) * 4289446682791507844955050547611764576542041 + (1124402026893837617869336246883037792281211 : Int) * 1564689893027194140345171817223076025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G034082P04LogArgument.num = (4289446682791507844955050547611764576542041 : Int) ∧ q11EdgeS000G034082P04LogArgument.den = (1564689893027194140345171817223076025000000 : Nat) := N3.canonical hInt2 (-410155578862476158612702744242370937684439) (1124402026893837617869336246883037792281211) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4289446682791507844955050547611764576542041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4289446682791507844955050547611764576542041 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4289446682791507844955050547611764576542041 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564689893027194140345171817223076025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564689893027194140345171817223076025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564689893027194140345171817223076025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3129379786054388280690343634446152050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4289446682791507844955050547611764576542041 : Int) * 1 * (3129379786054388280690343634446152050000000 : Int) = (4289446682791507844955050547611764576542041 : Int) * 1564689893027194140345171817223076025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G034082P04LogArgument / pow2z (1 : Int)) = N3.frac (4289446682791507844955050547611764576542041) (3129379786054388280690343634446152050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3129379786054388280690343634446152050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3129379786054388280690343634446152049999999 rfl
  have hInt41 : (4 : Int) * 3129379786054388280690343634446152050000000 < (4289446682791507844955050547611764576542041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350820904156970412103777105050685529626122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G034082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G034082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G034082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4289446682791507844955050547611764576542041 : Int) - (Nat.log2 1564689893027194140345171817223076025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G034082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G034082P04LogDown_exact : rdn (q11EdgeS000G034082P04LogArgument / pow2z q11EdgeS000G034082P04LogK) = q11EdgeS000G034082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G034082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P04LogArgument = N3.frac (4289446682791507844955050547611764576542041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6258759572108776561380687268892304100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4289446682791507844955050547611764576542041 : Int) * 1 * (6258759572108776561380687268892304100000000 : Int) = (4289446682791507844955050547611764576542041 : Int) * 1564689893027194140345171817223076025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P04LogArgument / pow2z q11EdgeS000G034082P04LogK) = N3.frac (4289446682791507844955050547611764576542041) (6258759572108776561380687268892304100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6258759572108776561380687268892304100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753551314779 : Int) * 6258759572108776561380687268892304100000000 ≤ (4289446682791507844955050547611764576542041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6234282802445970144548997331742551307330816 rfl
  have hInt18 : (4289446682791507844955050547611764576542041 : Int) * 1099511627776 < ((753551314779 : Int)+1) * 6258759572108776561380687268892304100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24476769662806416831689937149752792669183 rfl
  have hBridge19 : (rdn (q11EdgeS000G034082P04LogArgument / pow2z q11EdgeS000G034082P04LogK)) = N3.frac (753551314779) 1099511627776 := root129_rdn_cert (753551314779 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P04LogDown = N3.frac (753551314779) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753551314779 : Int) * 1099511627776 = (753551314779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G034082P04LogArgument / pow2z q11EdgeS000G034082P04LogK)) = q11EdgeS000G034082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P04LogUp_exact : rup (q11EdgeS000G034082P04LogArgument / pow2z q11EdgeS000G034082P04LogK) = q11EdgeS000G034082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G034082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P04LogArgument = N3.frac (4289446682791507844955050547611764576542041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6258759572108776561380687268892304100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4289446682791507844955050547611764576542041 : Int) * 1 * (6258759572108776561380687268892304100000000 : Int) = (4289446682791507844955050547611764576542041 : Int) * 1564689893027194140345171817223076025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P04LogArgument / pow2z q11EdgeS000G034082P04LogK) = N3.frac (4289446682791507844955050547611764576542041) (6258759572108776561380687268892304100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6258759572108776561380687268892304100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753551314780 : Int)-1) * 6258759572108776561380687268892304100000000 < (4289446682791507844955050547611764576542041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6234282802445970144548997331742551307330815 rfl
  have hInt18 : (4289446682791507844955050547611764576542041 : Int) * 1099511627776 ≤ (753551314780 : Int) * 6258759572108776561380687268892304100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24476769662806416831689937149752792669184 rfl
  have hBridge19 : (rup (q11EdgeS000G034082P04LogArgument / pow2z q11EdgeS000G034082P04LogK)) = N3.frac (753551314780) 1099511627776 := root129_rup_cert (753551314780 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P04LogUp = N3.frac (188387828695) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753551314780 : Int) * 274877906944 = (188387828695 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G034082P04LogArgument / pow2z q11EdgeS000G034082P04LogK)) = q11EdgeS000G034082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P04LogY_exact : logCoordinate q11EdgeS000G034082P04LogDown = q11EdgeS000G034082P04LogY := by
  have hBridge1 : q11EdgeS000G034082P04LogDown = N3.frac (753551314779) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((753551314779 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345960312997 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G034082P04LogDown - (1 : Rat)) = N3.frac (-345960312997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((753551314779 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853062942555 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G034082P04LogDown + (1 : Rat)) = N3.frac (1853062942555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345960312997 : Int) * 1099511627776 * (1853062942555 : Int) = (-345960312997 : Int) * 1099511627776 * (1853062942555 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G034082P04LogDown - (1 : Rat)) / (q11EdgeS000G034082P04LogDown + (1 : Rat))) = N3.frac (-345960312997) (1853062942555) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G034082P04LogDown = ((q11EdgeS000G034082P04LogDown - (1 : Rat)) / (q11EdgeS000G034082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G034082P04LogDown = N3.frac (-345960312997) (1853062942555) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G034082P04LogY = N3.frac (-345960312997) (1853062942555) := rfl
  have hInt23 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345960312997 : Int) * 1853062942555 = (-345960312997 : Int) * 1853062942555 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G034082P04LogDown = q11EdgeS000G034082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G034082P04LogH0 : Rat := ((334779371390503416166419696294505154757502404284393213567042829906048196799435624684883166000368411495687506631057039826106012 : Rat) / 330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125)
def q11EdgeS000G034082P04LogH1 : Rat := ((32805740112285008661905476277252214403381868905944096475887887283941567839768652642729256488122253543 : Rat) / 96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125)
def q11EdgeS000G034082P04LogH2 : Rat := ((5755439242696861605686951517313749696032462826039259428030446422102961008352 : Rat) / 28059133896821933747885673223873090774461399664613243372629937653462105828125)
def q11EdgeS000G034082P04LogH3 : Rat := ((1199884847199952148615220263194464498965364609986303 : Rat) / 8171352001097134632116497431483166216636149517633125)
def q11EdgeS000G034082P04LogH4 : Rat := ((38849461803297387393306356 : Rat) / 339950384637988927762874475)
def q11EdgeS000G034082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P04LogP1 : Rat := ((119688538168982207122009 : Rat) / 3433842269070595229928025)
def q11EdgeS000G034082P04LogP2 : Rat := ((14325346169027910665447875989509549202612196081 : Rat) / 11791272728855894130038235831866040716646680400625)
def q11EdgeS000G034082P04LogP3 : Rat := ((1714579741735580122171215941972848361649981903340789225545642198646729 : Rat) / 40489370702484752882951909413958283945831745547782457969162969196915015625)
def q11EdgeS000G034082P04LogP4 : Rat := ((205215542862482636449696720956261152975725337829429737464850045526362323071456938765591758561 : Rat) / 139034112566260724211882826284862787051168240809519615522473640902408515359529079235552510500390625)
def q11EdgeS000G034082P04LogP5 : Rat := ((24561948334764657175693267650205899724302122499715690676544627669755585362150421769696955180714014482500008997269049 : Rat) / 477421212572745283217769046785893894270927038670564477996334096884073086468299580605504053272627617314201724318453134765625)
def q11EdgeS000G034082P04LogP6 : Rat := ((2939783690770048632255221691019175716898980944855112246984549324667038850713083960130683019706034206837346469596529058334086470558942399441 : Rat) / 1639389139883230651157641137958491251281658216281218934201749868872138623622726304690960768381569728622894380071740271092224656388304628593994140625)
theorem q11EdgeS000G034082P04LogH6_exact : hsum (q11EdgeS000G034082P04LogY ^ 2) 6 0 = q11EdgeS000G034082P04LogH6 := by
  have hBridge1 : q11EdgeS000G034082P04LogY = N3.frac (-345960312997) (1853062942555) := rfl
  have hInt2 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345960312997 : Int) * (-345960312997 : Int) * (3433842269070595229928025 : Int) = (119688538168982207122009 : Int) * 1853062942555 * 1853062942555 := rfl
  have hBridge6 : (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) = N3.frac (119688538168982207122009) (3433842269070595229928025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P04LogY ^ 2) = (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) := pow_two q11EdgeS000G034082P04LogY
  have hBridge8 : (q11EdgeS000G034082P04LogY ^ 2) = N3.frac (119688538168982207122009) (3433842269070595229928025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G034082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G034082P04LogH5_exact : hsum (q11EdgeS000G034082P04LogY ^ 2) 5 1 = q11EdgeS000G034082P04LogH5 := by
  have hBridge1 : q11EdgeS000G034082P04LogY = N3.frac (-345960312997) (1853062942555) := rfl
  have hInt2 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345960312997 : Int) * (-345960312997 : Int) * (3433842269070595229928025 : Int) = (119688538168982207122009 : Int) * 1853062942555 * 1853062942555 := rfl
  have hBridge6 : (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) = N3.frac (119688538168982207122009) (3433842269070595229928025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P04LogY ^ 2) = (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) := pow_two q11EdgeS000G034082P04LogY
  have hBridge8 : (q11EdgeS000G034082P04LogY ^ 2) = N3.frac (119688538168982207122009) (3433842269070595229928025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119688538168982207122009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3433842269070595229928025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH6)) = q11EdgeS000G034082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P04LogY ^ 2) 5 0 q11EdgeS000G034082P04LogH6 q11EdgeS000G034082P04LogH5 q11EdgeS000G034082P04LogH6_exact hBridge32
theorem q11EdgeS000G034082P04LogH4_exact : hsum (q11EdgeS000G034082P04LogY ^ 2) 4 2 = q11EdgeS000G034082P04LogH4 := by
  have hBridge1 : q11EdgeS000G034082P04LogY = N3.frac (-345960312997) (1853062942555) := rfl
  have hInt2 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345960312997 : Int) * (-345960312997 : Int) * (3433842269070595229928025 : Int) = (119688538168982207122009 : Int) * 1853062942555 * 1853062942555 := rfl
  have hBridge6 : (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) = N3.frac (119688538168982207122009) (3433842269070595229928025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P04LogY ^ 2) = (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) := pow_two q11EdgeS000G034082P04LogY
  have hBridge8 : (q11EdgeS000G034082P04LogY ^ 2) = N3.frac (119688538168982207122009) (3433842269070595229928025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P04LogH4 = N3.frac (38849461803297387393306356) (339950384637988927762874475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37772264959776547529208275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119688538168982207122009 : Int) * (1 : Int) * (37772264959776547529208275 : Int) = (119688538168982207122009 : Int) * 3433842269070595229928025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH5) = N3.frac (119688538168982207122009) (37772264959776547529208275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37772264959776547529208275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339950384637988927762874475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37772264959776547529208275 + (119688538168982207122009 : Int) * 9) * (339950384637988927762874475 : Int) = (38849461803297387393306356 : Int) * 9 * 37772264959776547529208275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH5)) = N3.frac (38849461803297387393306356) (339950384637988927762874475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339950384637988927762874475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339950384637988927762874475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38849461803297387393306356 : Int) * 339950384637988927762874475 = (38849461803297387393306356 : Int) * 339950384637988927762874475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH5)) = q11EdgeS000G034082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P04LogY ^ 2) 4 1 q11EdgeS000G034082P04LogH5 q11EdgeS000G034082P04LogH4 q11EdgeS000G034082P04LogH5_exact hBridge32
theorem q11EdgeS000G034082P04LogH3_exact : hsum (q11EdgeS000G034082P04LogY ^ 2) 3 3 = q11EdgeS000G034082P04LogH3 := by
  have hBridge1 : q11EdgeS000G034082P04LogY = N3.frac (-345960312997) (1853062942555) := rfl
  have hInt2 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345960312997 : Int) * (-345960312997 : Int) * (3433842269070595229928025 : Int) = (119688538168982207122009 : Int) * 1853062942555 * 1853062942555 := rfl
  have hBridge6 : (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) = N3.frac (119688538168982207122009) (3433842269070595229928025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P04LogY ^ 2) = (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) := pow_two q11EdgeS000G034082P04LogY
  have hBridge8 : (q11EdgeS000G034082P04LogY ^ 2) = N3.frac (119688538168982207122009) (3433842269070595229928025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P04LogH3 = N3.frac (1199884847199952148615220263194464498965364609986303) (8171352001097134632116497431483166216636149517633125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P04LogH4 = N3.frac (38849461803297387393306356) (339950384637988927762874475) := rfl
  have hInt19 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339950384637988927762874475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1167336000156733518873785347354738030948021359661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119688538168982207122009 : Int) * (38849461803297387393306356 : Int) * (1167336000156733518873785347354738030948021359661875 : Int) = (4649835291888375677347845119960924002477607189204 : Int) * 3433842269070595229928025 * 339950384637988927762874475 := rfl
  have hBridge23 : ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH4) = N3.frac (4649835291888375677347845119960924002477607189204) (1167336000156733518873785347354738030948021359661875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1167336000156733518873785347354738030948021359661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8171352001097134632116497431483166216636149517633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1167336000156733518873785347354738030948021359661875 + (4649835291888375677347845119960924002477607189204 : Int) * 7) * (8171352001097134632116497431483166216636149517633125 : Int) = (1199884847199952148615220263194464498965364609986303 : Int) * 7 * 1167336000156733518873785347354738030948021359661875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH4)) = N3.frac (1199884847199952148615220263194464498965364609986303) (8171352001097134632116497431483166216636149517633125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8171352001097134632116497431483166216636149517633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8171352001097134632116497431483166216636149517633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1199884847199952148615220263194464498965364609986303 : Int) * 8171352001097134632116497431483166216636149517633125 = (1199884847199952148615220263194464498965364609986303 : Int) * 8171352001097134632116497431483166216636149517633125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH4)) = q11EdgeS000G034082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P04LogY ^ 2) 3 2 q11EdgeS000G034082P04LogH4 q11EdgeS000G034082P04LogH3 q11EdgeS000G034082P04LogH4_exact hBridge32
theorem q11EdgeS000G034082P04LogH2_exact : hsum (q11EdgeS000G034082P04LogY ^ 2) 2 4 = q11EdgeS000G034082P04LogH2 := by
  have hBridge1 : q11EdgeS000G034082P04LogY = N3.frac (-345960312997) (1853062942555) := rfl
  have hInt2 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345960312997 : Int) * (-345960312997 : Int) * (3433842269070595229928025 : Int) = (119688538168982207122009 : Int) * 1853062942555 * 1853062942555 := rfl
  have hBridge6 : (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) = N3.frac (119688538168982207122009) (3433842269070595229928025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P04LogY ^ 2) = (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) := pow_two q11EdgeS000G034082P04LogY
  have hBridge8 : (q11EdgeS000G034082P04LogY ^ 2) = N3.frac (119688538168982207122009) (3433842269070595229928025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P04LogH2 = N3.frac (5755439242696861605686951517313749696032462826039259428030446422102961008352) (28059133896821933747885673223873090774461399664613243372629937653462105828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P04LogH3 = N3.frac (1199884847199952148615220263194464498965364609986303) (8171352001097134632116497431483166216636149517633125) := rfl
  have hInt19 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8171352001097134632116497431483166216636149517633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28059133896821933747885673223873090774461399664613243372629937653462105828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119688538168982207122009 : Int) * (1199884847199952148615220263194464498965364609986303 : Int) * (28059133896821933747885673223873090774461399664613243372629937653462105828125 : Int) = (143612463332474856109816872539131541140182893116610753504458891410539842727 : Int) * 3433842269070595229928025 * 8171352001097134632116497431483166216636149517633125 := rfl
  have hBridge23 : ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH3) = N3.frac (143612463332474856109816872539131541140182893116610753504458891410539842727) (28059133896821933747885673223873090774461399664613243372629937653462105828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28059133896821933747885673223873090774461399664613243372629937653462105828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28059133896821933747885673223873090774461399664613243372629937653462105828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28059133896821933747885673223873090774461399664613243372629937653462105828125 + (143612463332474856109816872539131541140182893116610753504458891410539842727 : Int) * 5) * (28059133896821933747885673223873090774461399664613243372629937653462105828125 : Int) = (5755439242696861605686951517313749696032462826039259428030446422102961008352 : Int) * 5 * 28059133896821933747885673223873090774461399664613243372629937653462105828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH3)) = N3.frac (5755439242696861605686951517313749696032462826039259428030446422102961008352) (28059133896821933747885673223873090774461399664613243372629937653462105828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28059133896821933747885673223873090774461399664613243372629937653462105828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28059133896821933747885673223873090774461399664613243372629937653462105828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5755439242696861605686951517313749696032462826039259428030446422102961008352 : Int) * 28059133896821933747885673223873090774461399664613243372629937653462105828125 = (5755439242696861605686951517313749696032462826039259428030446422102961008352 : Int) * 28059133896821933747885673223873090774461399664613243372629937653462105828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH3)) = q11EdgeS000G034082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P04LogY ^ 2) 2 3 q11EdgeS000G034082P04LogH3 q11EdgeS000G034082P04LogH2 q11EdgeS000G034082P04LogH3_exact hBridge32
theorem q11EdgeS000G034082P04LogH1_exact : hsum (q11EdgeS000G034082P04LogY ^ 2) 1 5 = q11EdgeS000G034082P04LogH1 := by
  have hBridge1 : q11EdgeS000G034082P04LogY = N3.frac (-345960312997) (1853062942555) := rfl
  have hInt2 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345960312997 : Int) * (-345960312997 : Int) * (3433842269070595229928025 : Int) = (119688538168982207122009 : Int) * 1853062942555 * 1853062942555 := rfl
  have hBridge6 : (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) = N3.frac (119688538168982207122009) (3433842269070595229928025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P04LogY ^ 2) = (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) := pow_two q11EdgeS000G034082P04LogY
  have hBridge8 : (q11EdgeS000G034082P04LogY ^ 2) = N3.frac (119688538168982207122009) (3433842269070595229928025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P04LogH1 = N3.frac (32805740112285008661905476277252214403381868905944096475887887283941567839768652642729256488122253543) (96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P04LogH2 = N3.frac (5755439242696861605686951517313749696032462826039259428030446422102961008352) (28059133896821933747885673223873090774461399664613243372629937653462105828125) := rfl
  have hInt19 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28059133896821933747885673223873090774461399664613243372629937653462105828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119688538168982207122009 : Int) * (5755439242696861605686951517313749696032462826039259428030446422102961008352 : Int) * (96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125 : Int) = (688860109478781368960543405448910594562005278945065290196476235485200791717435339316626562532019168 : Int) * 3433842269070595229928025 * 28059133896821933747885673223873090774461399664613243372629937653462105828125 := rfl
  have hBridge23 : ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH2) = N3.frac (688860109478781368960543405448910594562005278945065290196476235485200791717435339316626562532019168) (96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125 + (688860109478781368960543405448910594562005278945065290196476235485200791717435339316626562532019168 : Int) * 3) * (96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125 : Int) = (32805740112285008661905476277252214403381868905944096475887887283941567839768652642729256488122253543 : Int) * 3 * 96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH2)) = N3.frac (32805740112285008661905476277252214403381868905944096475887887283941567839768652642729256488122253543) (96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32805740112285008661905476277252214403381868905944096475887887283941567839768652642729256488122253543 : Int) * 96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125 = (32805740112285008661905476277252214403381868905944096475887887283941567839768652642729256488122253543 : Int) * 96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH2)) = q11EdgeS000G034082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P04LogY ^ 2) 1 4 q11EdgeS000G034082P04LogH2 q11EdgeS000G034082P04LogH1 q11EdgeS000G034082P04LogH2_exact hBridge32
theorem q11EdgeS000G034082P04LogH0_exact : hsum (q11EdgeS000G034082P04LogY ^ 2) 0 6 = q11EdgeS000G034082P04LogH0 := by
  have hBridge1 : q11EdgeS000G034082P04LogY = N3.frac (-345960312997) (1853062942555) := rfl
  have hInt2 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345960312997 : Int) * (-345960312997 : Int) * (3433842269070595229928025 : Int) = (119688538168982207122009 : Int) * 1853062942555 * 1853062942555 := rfl
  have hBridge6 : (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) = N3.frac (119688538168982207122009) (3433842269070595229928025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P04LogY ^ 2) = (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) := pow_two q11EdgeS000G034082P04LogY
  have hBridge8 : (q11EdgeS000G034082P04LogY ^ 2) = N3.frac (119688538168982207122009) (3433842269070595229928025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P04LogH0 = N3.frac (334779371390503416166419696294505154757502404284393213567042829906048196799435624684883166000368411495687506631057039826106012) (330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P04LogH1 = N3.frac (32805740112285008661905476277252214403381868905944096475887887283941567839768652642729256488122253543) (96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125) := rfl
  have hInt19 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119688538168982207122009 : Int) * (32805740112285008661905476277252214403381868905944096475887887283941567839768652642729256488122253543 : Int) * (330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125 : Int) = (3926471077590934896505746871880686027749966485692030315583300765385547876904015325268857082437472696945711678369017433527887 : Int) * 3433842269070595229928025 * 96350640008418681878834798615409911426459590880997093557074233145369101144153651910237889776770703125 := rfl
  have hBridge23 : ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH1) = N3.frac (3926471077590934896505746871880686027749966485692030315583300765385547876904015325268857082437472696945711678369017433527887) (330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125 + (3926471077590934896505746871880686027749966485692030315583300765385547876904015325268857082437472696945711678369017433527887 : Int) * 1) * (330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125 : Int) = (334779371390503416166419696294505154757502404284393213567042829906048196799435624684883166000368411495687506631057039826106012 : Int) * 1 * 330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH1)) = N3.frac (334779371390503416166419696294505154757502404284393213567042829906048196799435624684883166000368411495687506631057039826106012) (330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (334779371390503416166419696294505154757502404284393213567042829906048196799435624684883166000368411495687506631057039826106012 : Int) * 330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125 = (334779371390503416166419696294505154757502404284393213567042829906048196799435624684883166000368411495687506631057039826106012 : Int) * 330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P04LogY ^ 2) * q11EdgeS000G034082P04LogH1)) = q11EdgeS000G034082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P04LogY ^ 2) 0 5 q11EdgeS000G034082P04LogH1 q11EdgeS000G034082P04LogH0 q11EdgeS000G034082P04LogH1_exact hBridge32
theorem q11EdgeS000G034082P04LogP0_exact : (q11EdgeS000G034082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P04LogP0 := by
  have hBridge1 : q11EdgeS000G034082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G034082P04LogP1_exact : (q11EdgeS000G034082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P04LogP1 := by
  have hBridge1 : q11EdgeS000G034082P04LogP1 = N3.frac (119688538168982207122009) (3433842269070595229928025) := rfl
  have hBridge2 : q11EdgeS000G034082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P04LogY = N3.frac (-345960312997) (1853062942555) := rfl
  have hInt4 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345960312997 : Int) * (-345960312997 : Int) * (3433842269070595229928025 : Int) = (119688538168982207122009 : Int) * 1853062942555 * 1853062942555 := rfl
  have hBridge8 : (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) = N3.frac (119688538168982207122009) (3433842269070595229928025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P04LogY ^ 2) = (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) := pow_two q11EdgeS000G034082P04LogY
  have hBridge10 : (q11EdgeS000G034082P04LogY ^ 2) = N3.frac (119688538168982207122009) (3433842269070595229928025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119688538168982207122009 : Int) * (3433842269070595229928025 : Int) = (119688538168982207122009 : Int) * 1 * 3433842269070595229928025 := rfl
  have hBridge15 : (q11EdgeS000G034082P04LogP0 * (q11EdgeS000G034082P04LogY ^ 2)) = N3.frac (119688538168982207122009) (3433842269070595229928025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119688538168982207122009 : Int) * 3433842269070595229928025 = (119688538168982207122009 : Int) * 3433842269070595229928025 := rfl
  have hBridge19 : (q11EdgeS000G034082P04LogP0 * (q11EdgeS000G034082P04LogY ^ 2)) = q11EdgeS000G034082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P04LogY ^ 2) 0 q11EdgeS000G034082P04LogP0 q11EdgeS000G034082P04LogP1 q11EdgeS000G034082P04LogP0_exact hBridge19
theorem q11EdgeS000G034082P04LogP2_exact : (q11EdgeS000G034082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P04LogP2 := by
  have hBridge1 : q11EdgeS000G034082P04LogP2 = N3.frac (14325346169027910665447875989509549202612196081) (11791272728855894130038235831866040716646680400625) := rfl
  have hBridge2 : q11EdgeS000G034082P04LogP1 = N3.frac (119688538168982207122009) (3433842269070595229928025) := rfl
  have hBridge3 : q11EdgeS000G034082P04LogY = N3.frac (-345960312997) (1853062942555) := rfl
  have hInt4 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345960312997 : Int) * (-345960312997 : Int) * (3433842269070595229928025 : Int) = (119688538168982207122009 : Int) * 1853062942555 * 1853062942555 := rfl
  have hBridge8 : (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) = N3.frac (119688538168982207122009) (3433842269070595229928025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P04LogY ^ 2) = (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) := pow_two q11EdgeS000G034082P04LogY
  have hBridge10 : (q11EdgeS000G034082P04LogY ^ 2) = N3.frac (119688538168982207122009) (3433842269070595229928025) := hBridge9.trans hBridge8
  have hInt11 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11791272728855894130038235831866040716646680400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119688538168982207122009 : Int) * (119688538168982207122009 : Int) * (11791272728855894130038235831866040716646680400625 : Int) = (14325346169027910665447875989509549202612196081 : Int) * 3433842269070595229928025 * 3433842269070595229928025 := rfl
  have hBridge15 : (q11EdgeS000G034082P04LogP1 * (q11EdgeS000G034082P04LogY ^ 2)) = N3.frac (14325346169027910665447875989509549202612196081) (11791272728855894130038235831866040716646680400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11791272728855894130038235831866040716646680400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11791272728855894130038235831866040716646680400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14325346169027910665447875989509549202612196081 : Int) * 11791272728855894130038235831866040716646680400625 = (14325346169027910665447875989509549202612196081 : Int) * 11791272728855894130038235831866040716646680400625 := rfl
  have hBridge19 : (q11EdgeS000G034082P04LogP1 * (q11EdgeS000G034082P04LogY ^ 2)) = q11EdgeS000G034082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P04LogY ^ 2) 1 q11EdgeS000G034082P04LogP1 q11EdgeS000G034082P04LogP2 q11EdgeS000G034082P04LogP1_exact hBridge19
theorem q11EdgeS000G034082P04LogP3_exact : (q11EdgeS000G034082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P04LogP3 := by
  have hBridge1 : q11EdgeS000G034082P04LogP3 = N3.frac (1714579741735580122171215941972848361649981903340789225545642198646729) (40489370702484752882951909413958283945831745547782457969162969196915015625) := rfl
  have hBridge2 : q11EdgeS000G034082P04LogP2 = N3.frac (14325346169027910665447875989509549202612196081) (11791272728855894130038235831866040716646680400625) := rfl
  have hBridge3 : q11EdgeS000G034082P04LogY = N3.frac (-345960312997) (1853062942555) := rfl
  have hInt4 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345960312997 : Int) * (-345960312997 : Int) * (3433842269070595229928025 : Int) = (119688538168982207122009 : Int) * 1853062942555 * 1853062942555 := rfl
  have hBridge8 : (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) = N3.frac (119688538168982207122009) (3433842269070595229928025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P04LogY ^ 2) = (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) := pow_two q11EdgeS000G034082P04LogY
  have hBridge10 : (q11EdgeS000G034082P04LogY ^ 2) = N3.frac (119688538168982207122009) (3433842269070595229928025) := hBridge9.trans hBridge8
  have hInt11 : (11791272728855894130038235831866040716646680400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40489370702484752882951909413958283945831745547782457969162969196915015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14325346169027910665447875989509549202612196081 : Int) * (119688538168982207122009 : Int) * (40489370702484752882951909413958283945831745547782457969162969196915015625 : Int) = (1714579741735580122171215941972848361649981903340789225545642198646729 : Int) * 11791272728855894130038235831866040716646680400625 * 3433842269070595229928025 := rfl
  have hBridge15 : (q11EdgeS000G034082P04LogP2 * (q11EdgeS000G034082P04LogY ^ 2)) = N3.frac (1714579741735580122171215941972848361649981903340789225545642198646729) (40489370702484752882951909413958283945831745547782457969162969196915015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40489370702484752882951909413958283945831745547782457969162969196915015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40489370702484752882951909413958283945831745547782457969162969196915015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1714579741735580122171215941972848361649981903340789225545642198646729 : Int) * 40489370702484752882951909413958283945831745547782457969162969196915015625 = (1714579741735580122171215941972848361649981903340789225545642198646729 : Int) * 40489370702484752882951909413958283945831745547782457969162969196915015625 := rfl
  have hBridge19 : (q11EdgeS000G034082P04LogP2 * (q11EdgeS000G034082P04LogY ^ 2)) = q11EdgeS000G034082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P04LogY ^ 2) 2 q11EdgeS000G034082P04LogP2 q11EdgeS000G034082P04LogP3 q11EdgeS000G034082P04LogP2_exact hBridge19
theorem q11EdgeS000G034082P04LogP4_exact : (q11EdgeS000G034082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P04LogP4 := by
  have hBridge1 : q11EdgeS000G034082P04LogP4 = N3.frac (205215542862482636449696720956261152975725337829429737464850045526362323071456938765591758561) (139034112566260724211882826284862787051168240809519615522473640902408515359529079235552510500390625) := rfl
  have hBridge2 : q11EdgeS000G034082P04LogP3 = N3.frac (1714579741735580122171215941972848361649981903340789225545642198646729) (40489370702484752882951909413958283945831745547782457969162969196915015625) := rfl
  have hBridge3 : q11EdgeS000G034082P04LogY = N3.frac (-345960312997) (1853062942555) := rfl
  have hInt4 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345960312997 : Int) * (-345960312997 : Int) * (3433842269070595229928025 : Int) = (119688538168982207122009 : Int) * 1853062942555 * 1853062942555 := rfl
  have hBridge8 : (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) = N3.frac (119688538168982207122009) (3433842269070595229928025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P04LogY ^ 2) = (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) := pow_two q11EdgeS000G034082P04LogY
  have hBridge10 : (q11EdgeS000G034082P04LogY ^ 2) = N3.frac (119688538168982207122009) (3433842269070595229928025) := hBridge9.trans hBridge8
  have hInt11 : (40489370702484752882951909413958283945831745547782457969162969196915015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139034112566260724211882826284862787051168240809519615522473640902408515359529079235552510500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1714579741735580122171215941972848361649981903340789225545642198646729 : Int) * (119688538168982207122009 : Int) * (139034112566260724211882826284862787051168240809519615522473640902408515359529079235552510500390625 : Int) = (205215542862482636449696720956261152975725337829429737464850045526362323071456938765591758561 : Int) * 40489370702484752882951909413958283945831745547782457969162969196915015625 * 3433842269070595229928025 := rfl
  have hBridge15 : (q11EdgeS000G034082P04LogP3 * (q11EdgeS000G034082P04LogY ^ 2)) = N3.frac (205215542862482636449696720956261152975725337829429737464850045526362323071456938765591758561) (139034112566260724211882826284862787051168240809519615522473640902408515359529079235552510500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139034112566260724211882826284862787051168240809519615522473640902408515359529079235552510500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139034112566260724211882826284862787051168240809519615522473640902408515359529079235552510500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (205215542862482636449696720956261152975725337829429737464850045526362323071456938765591758561 : Int) * 139034112566260724211882826284862787051168240809519615522473640902408515359529079235552510500390625 = (205215542862482636449696720956261152975725337829429737464850045526362323071456938765591758561 : Int) * 139034112566260724211882826284862787051168240809519615522473640902408515359529079235552510500390625 := rfl
  have hBridge19 : (q11EdgeS000G034082P04LogP3 * (q11EdgeS000G034082P04LogY ^ 2)) = q11EdgeS000G034082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P04LogY ^ 2) 3 q11EdgeS000G034082P04LogP3 q11EdgeS000G034082P04LogP4 q11EdgeS000G034082P04LogP3_exact hBridge19
theorem q11EdgeS000G034082P04LogP5_exact : (q11EdgeS000G034082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P04LogP5 := by
  have hBridge1 : q11EdgeS000G034082P04LogP5 = N3.frac (24561948334764657175693267650205899724302122499715690676544627669755585362150421769696955180714014482500008997269049) (477421212572745283217769046785893894270927038670564477996334096884073086468299580605504053272627617314201724318453134765625) := rfl
  have hBridge2 : q11EdgeS000G034082P04LogP4 = N3.frac (205215542862482636449696720956261152975725337829429737464850045526362323071456938765591758561) (139034112566260724211882826284862787051168240809519615522473640902408515359529079235552510500390625) := rfl
  have hBridge3 : q11EdgeS000G034082P04LogY = N3.frac (-345960312997) (1853062942555) := rfl
  have hInt4 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345960312997 : Int) * (-345960312997 : Int) * (3433842269070595229928025 : Int) = (119688538168982207122009 : Int) * 1853062942555 * 1853062942555 := rfl
  have hBridge8 : (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) = N3.frac (119688538168982207122009) (3433842269070595229928025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P04LogY ^ 2) = (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) := pow_two q11EdgeS000G034082P04LogY
  have hBridge10 : (q11EdgeS000G034082P04LogY ^ 2) = N3.frac (119688538168982207122009) (3433842269070595229928025) := hBridge9.trans hBridge8
  have hInt11 : (139034112566260724211882826284862787051168240809519615522473640902408515359529079235552510500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (477421212572745283217769046785893894270927038670564477996334096884073086468299580605504053272627617314201724318453134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (205215542862482636449696720956261152975725337829429737464850045526362323071456938765591758561 : Int) * (119688538168982207122009 : Int) * (477421212572745283217769046785893894270927038670564477996334096884073086468299580605504053272627617314201724318453134765625 : Int) = (24561948334764657175693267650205899724302122499715690676544627669755585362150421769696955180714014482500008997269049 : Int) * 139034112566260724211882826284862787051168240809519615522473640902408515359529079235552510500390625 * 3433842269070595229928025 := rfl
  have hBridge15 : (q11EdgeS000G034082P04LogP4 * (q11EdgeS000G034082P04LogY ^ 2)) = N3.frac (24561948334764657175693267650205899724302122499715690676544627669755585362150421769696955180714014482500008997269049) (477421212572745283217769046785893894270927038670564477996334096884073086468299580605504053272627617314201724318453134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (477421212572745283217769046785893894270927038670564477996334096884073086468299580605504053272627617314201724318453134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (477421212572745283217769046785893894270927038670564477996334096884073086468299580605504053272627617314201724318453134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24561948334764657175693267650205899724302122499715690676544627669755585362150421769696955180714014482500008997269049 : Int) * 477421212572745283217769046785893894270927038670564477996334096884073086468299580605504053272627617314201724318453134765625 = (24561948334764657175693267650205899724302122499715690676544627669755585362150421769696955180714014482500008997269049 : Int) * 477421212572745283217769046785893894270927038670564477996334096884073086468299580605504053272627617314201724318453134765625 := rfl
  have hBridge19 : (q11EdgeS000G034082P04LogP4 * (q11EdgeS000G034082P04LogY ^ 2)) = q11EdgeS000G034082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P04LogY ^ 2) 4 q11EdgeS000G034082P04LogP4 q11EdgeS000G034082P04LogP5 q11EdgeS000G034082P04LogP4_exact hBridge19
theorem q11EdgeS000G034082P04LogP6_exact : (q11EdgeS000G034082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P04LogP6 := by
  have hBridge1 : q11EdgeS000G034082P04LogP6 = N3.frac (2939783690770048632255221691019175716898980944855112246984549324667038850713083960130683019706034206837346469596529058334086470558942399441) (1639389139883230651157641137958491251281658216281218934201749868872138623622726304690960768381569728622894380071740271092224656388304628593994140625) := rfl
  have hBridge2 : q11EdgeS000G034082P04LogP5 = N3.frac (24561948334764657175693267650205899724302122499715690676544627669755585362150421769696955180714014482500008997269049) (477421212572745283217769046785893894270927038670564477996334096884073086468299580605504053272627617314201724318453134765625) := rfl
  have hBridge3 : q11EdgeS000G034082P04LogY = N3.frac (-345960312997) (1853062942555) := rfl
  have hInt4 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345960312997 : Int) * (-345960312997 : Int) * (3433842269070595229928025 : Int) = (119688538168982207122009 : Int) * 1853062942555 * 1853062942555 := rfl
  have hBridge8 : (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) = N3.frac (119688538168982207122009) (3433842269070595229928025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P04LogY ^ 2) = (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) := pow_two q11EdgeS000G034082P04LogY
  have hBridge10 : (q11EdgeS000G034082P04LogY ^ 2) = N3.frac (119688538168982207122009) (3433842269070595229928025) := hBridge9.trans hBridge8
  have hInt11 : (477421212572745283217769046785893894270927038670564477996334096884073086468299580605504053272627617314201724318453134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1639389139883230651157641137958491251281658216281218934201749868872138623622726304690960768381569728622894380071740271092224656388304628593994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24561948334764657175693267650205899724302122499715690676544627669755585362150421769696955180714014482500008997269049 : Int) * (119688538168982207122009 : Int) * (1639389139883230651157641137958491251281658216281218934201749868872138623622726304690960768381569728622894380071740271092224656388304628593994140625 : Int) = (2939783690770048632255221691019175716898980944855112246984549324667038850713083960130683019706034206837346469596529058334086470558942399441 : Int) * 477421212572745283217769046785893894270927038670564477996334096884073086468299580605504053272627617314201724318453134765625 * 3433842269070595229928025 := rfl
  have hBridge15 : (q11EdgeS000G034082P04LogP5 * (q11EdgeS000G034082P04LogY ^ 2)) = N3.frac (2939783690770048632255221691019175716898980944855112246984549324667038850713083960130683019706034206837346469596529058334086470558942399441) (1639389139883230651157641137958491251281658216281218934201749868872138623622726304690960768381569728622894380071740271092224656388304628593994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1639389139883230651157641137958491251281658216281218934201749868872138623622726304690960768381569728622894380071740271092224656388304628593994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1639389139883230651157641137958491251281658216281218934201749868872138623622726304690960768381569728622894380071740271092224656388304628593994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2939783690770048632255221691019175716898980944855112246984549324667038850713083960130683019706034206837346469596529058334086470558942399441 : Int) * 1639389139883230651157641137958491251281658216281218934201749868872138623622726304690960768381569728622894380071740271092224656388304628593994140625 = (2939783690770048632255221691019175716898980944855112246984549324667038850713083960130683019706034206837346469596529058334086470558942399441 : Int) * 1639389139883230651157641137958491251281658216281218934201749868872138623622726304690960768381569728622894380071740271092224656388304628593994140625 := rfl
  have hBridge19 : (q11EdgeS000G034082P04LogP5 * (q11EdgeS000G034082P04LogY ^ 2)) = q11EdgeS000G034082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P04LogY ^ 2) 5 q11EdgeS000G034082P04LogP5 q11EdgeS000G034082P04LogP6 q11EdgeS000G034082P04LogP5_exact hBridge19
def q11EdgeS000G034082P04LogPositive : QI := ⟨((1108824593157 : Rat) / 1099511627776), ((1108824594685 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G034082P04LogPositive_exact : logPos q11EdgeS000G034082P04LogArgument q11EdgeS000G034082P04LogK = q11EdgeS000G034082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G034082P04LogArgument q11EdgeS000G034082P04LogK q11EdgeS000G034082P04LogDown q11EdgeS000G034082P04LogUp q11EdgeS000G034082P04LogY q11EdgeS000G034082P04LogH0 q11EdgeS000G034082P04LogP6 q11EdgeS000G034082P04LogPositive
    q11EdgeS000G034082P04LogDown_exact q11EdgeS000G034082P04LogUp_exact q11EdgeS000G034082P04LogY_exact q11EdgeS000G034082P04LogH0_exact q11EdgeS000G034082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P04LogDown = N3.frac (753551314779) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G034082P04LogUp = N3.frac (188387828695) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G034082P04LogY = N3.frac (-345960312997) (1853062942555) := rfl
  have hBridge7 : q11EdgeS000G034082P04LogH0 = N3.frac (334779371390503416166419696294505154757502404284393213567042829906048196799435624684883166000368411495687506631057039826106012) (330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125) := rfl
  have hBridge8 : q11EdgeS000G034082P04LogP6 = N3.frac (2939783690770048632255221691019175716898980944855112246984549324667038850713083960130683019706034206837346469596529058334086470558942399441) (1639389139883230651157641137958491251281658216281218934201749868872138623622726304690960768381569728622894380071740271092224656388304628593994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (753551314779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753551314778 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G034082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853062942555 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853062942554 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345960312997 : Int) * 1 < (0 : Int) * 1853062942555 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345960312996 rfl
  have hBridge16 : q11EdgeS000G034082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G034082P04LogY) = N3.frac (345960312997) (1853062942555) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345960312997) (1853062942555))
  have hInt18 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (613091249006701682804213066308729941315098635463945821393109877567891098714967324279926670463343883452670087486690513781694551705224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345960312997 : Int) * (334779371390503416166419696294505154757502404284393213567042829906048196799435624684883166000368411495687506631057039826106012 : Int) * (613091249006701682804213066308729941315098635463945821393109877567891098714967324279926670463343883452670087486690513781694551705224609375 : Int) = (-115820376111197468970332307970912684431135455420208709967876804278001066268100202348934399603863764258359742709783006499199930363223437964 : Int) * 1853062942555 * 330852900312912481269913949422624468729752437798701183251459529140662648922531609359614308917930938798741794952688022392578125 := rfl
  have hBridge22 : (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogH0) = N3.frac (-115820376111197468970332307970912684431135455420208709967876804278001066268100202348934399603863764258359742709783006499199930363223437964) (613091249006701682804213066308729941315098635463945821393109877567891098714967324279926670463343883452670087486690513781694551705224609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (613091249006701682804213066308729941315098635463945821393109877567891098714967324279926670463343883452670087486690513781694551705224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (613091249006701682804213066308729941315098635463945821393109877567891098714967324279926670463343883452670087486690513781694551705224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-115820376111197468970332307970912684431135455420208709967876804278001066268100202348934399603863764258359742709783006499199930363223437964 : Int) * (613091249006701682804213066308729941315098635463945821393109877567891098714967324279926670463343883452670087486690513781694551705224609375 : Int) = (-231640752222394937940664615941825368862270910840417419935753608556002132536200404697868799207727528516719485419566012998399860726446875928 : Int) * 1 * 613091249006701682804213066308729941315098635463945821393109877567891098714967324279926670463343883452670087486690513781694551705224609375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogH0)) = N3.frac (-231640752222394937940664615941825368862270910840417419935753608556002132536200404697868799207727528516719485419566012998399860726446875928) (613091249006701682804213066308729941315098635463945821393109877567891098714967324279926670463343883452670087486690513781694551705224609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1639389139883230651157641137958491251281658216281218934201749868872138623622726304690960768381569728622894380071740271092224656388304628593994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3037891263544729899533947204278080503548213489361868167594075542042290596946196840342033261367215406351853467876711578749851225548035553750113174626990966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345960312997 : Int) * (2939783690770048632255221691019175716898980944855112246984549324667038850713083960130683019706034206837346469596529058334086470558942399441 : Int) * (3037891263544729899533947204278080503548213489361868167594075542042290596946196840342033261367215406351853467876711578749851225548035553750113174626990966796875 : Int) = (1017048485802281884767928246212617654947313309912413429782342653784793733601857683489951366520892713127037022090548137326066226748634738047902557834677 : Int) * 1853062942555 * 1639389139883230651157641137958491251281658216281218934201749868872138623622726304690960768381569728622894380071740271092224656388304628593994140625 := rfl
  have hBridge32 : ((-q11EdgeS000G034082P04LogY) * q11EdgeS000G034082P04LogP6) = N3.frac (1017048485802281884767928246212617654947313309912413429782342653784793733601857683489951366520892713127037022090548137326066226748634738047902557834677) (3037891263544729899533947204278080503548213489361868167594075542042290596946196840342033261367215406351853467876711578749851225548035553750113174626990966796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853062942555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345960312997 : Int) * (-345960312997 : Int) * (3433842269070595229928025 : Int) = (119688538168982207122009 : Int) * 1853062942555 * 1853062942555 := rfl
  have hBridge37 : (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) = N3.frac (119688538168982207122009) (3433842269070595229928025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G034082P04LogY ^ 2) = (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogY) := pow_two q11EdgeS000G034082P04LogY
  have hBridge39 : (q11EdgeS000G034082P04LogY ^ 2) = N3.frac (119688538168982207122009) (3433842269070595229928025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3433842269070595229928025 - (119688538168982207122009 : Int) * 1) * (3433842269070595229928025 : Int) = (3314153730901613022806016 : Int) * 1 * 3433842269070595229928025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G034082P04LogY ^ 2)) = N3.frac (3314153730901613022806016) (3433842269070595229928025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3037891263544729899533947204278080503548213489361868167594075542042290596946196840342033261367215406351853467876711578749851225548035553750113174626990966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3433842269070595229928025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2932003824355974359791786078018459317728335114380421835231809527956841868554159190977636156911534952033210451816164425278623602308321232104038019891200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3314153730901613022806016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1017048485802281884767928246212617654947313309912413429782342653784793733601857683489951366520892713127037022090548137326066226748634738047902557834677 : Int) * 3433842269070595229928025 * (2932003824355974359791786078018459317728335114380421835231809527956841868554159190977636156911534952033210451816164425278623602308321232104038019891200000000000 : Int) = (1017048485802281884767928246212617654947313309912413429782342653784793733601857683489951366520892713127037022090548137326066226748634738047902557834677 : Int) * 3037891263544729899533947204278080503548213489361868167594075542042290596946196840342033261367215406351853467876711578749851225548035553750113174626990966796875 * (3314153730901613022806016 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G034082P04LogY) * q11EdgeS000G034082P04LogP6) / ((1 : Rat) - (q11EdgeS000G034082P04LogY ^ 2))) = N3.frac (1017048485802281884767928246212617654947313309912413429782342653784793733601857683489951366520892713127037022090548137326066226748634738047902557834677) (2932003824355974359791786078018459317728335114380421835231809527956841868554159190977636156911534952033210451816164425278623602308321232104038019891200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2932003824355974359791786078018459317728335114380421835231809527956841868554159190977636156911534952033210451816164425278623602308321232104038019891200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1466001912177987179895893039009229658864167557190210917615904763978420934277079595488818078455767476016605225908082212639311801154160616052019009945600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1017048485802281884767928246212617654947313309912413429782342653784793733601857683489951366520892713127037022090548137326066226748634738047902557834677 : Int) * (1466001912177987179895893039009229658864167557190210917615904763978420934277079595488818078455767476016605225908082212639311801154160616052019009945600000000000 : Int) = (1017048485802281884767928246212617654947313309912413429782342653784793733601857683489951366520892713127037022090548137326066226748634738047902557834677 : Int) * 1 * 2932003824355974359791786078018459317728335114380421835231809527956841868554159190977636156911534952033210451816164425278623602308321232104038019891200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G034082P04LogY) * q11EdgeS000G034082P04LogP6) / ((1 : Rat) - (q11EdgeS000G034082P04LogY ^ 2)))) = N3.frac (1017048485802281884767928246212617654947313309912413429782342653784793733601857683489951366520892713127037022090548137326066226748634738047902557834677) (1466001912177987179895893039009229658864167557190210917615904763978420934277079595488818078455767476016605225908082212639311801154160616052019009945600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G034082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G034082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G034082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G034082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((188387828695 : Int) * 1099511627776 - (753551314779 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G034082P04LogUp - q11EdgeS000G034082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753551314779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (753551314779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (753551314779 : Int) = (1 : Int) * 1099511627776 * (753551314779 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G034082P04LogUp - q11EdgeS000G034082P04LogDown) / q11EdgeS000G034082P04LogDown) = N3.frac (1) (753551314779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (613091249006701682804213066308729941315098635463945821393109877567891098714967324279926670463343883452670087486690513781694551705224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1466001912177987179895893039009229658864167557190210917615904763978420934277079595488818078455767476016605225908082212639311801154160616052019009945600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (67729288342623007711190258402226410239524541142187744393854800095803047163601077311583395224656457391967161436953398223936205213322220461603278259486720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-231640752222394937940664615941825368862270910840417419935753608556002132536200404697868799207727528516719485419566012998399860726446875928 : Int) * 1466001912177987179895893039009229658864167557190210917615904763978420934277079595488818078455767476016605225908082212639311801154160616052019009945600000000000 - (1017048485802281884767928246212617654947313309912413429782342653784793733601857683489951366520892713127037022090548137326066226748634738047902557834677 : Int) * 613091249006701682804213066308729941315098635463945821393109877567891098714967324279926670463343883452670087486690513781694551705224609375) * (67729288342623007711190258402226410239524541142187744393854800095803047163601077311583395224656457391967161436953398223936205213322220461603278259486720000000000 : Int) = (-25589768820544516441580923883614583928039011442946205626335755201227634786101518851246964646585013928715746372059165799257570815329257096803510121519462824094839 : Int) * 613091249006701682804213066308729941315098635463945821393109877567891098714967324279926670463343883452670087486690513781694551705224609375 * 1466001912177987179895893039009229658864167557190210917615904763978420934277079595488818078455767476016605225908082212639311801154160616052019009945600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P04LogY) * q11EdgeS000G034082P04LogP6) / ((1 : Rat) - (q11EdgeS000G034082P04LogY ^ 2))))) = N3.frac (-25589768820544516441580923883614583928039011442946205626335755201227634786101518851246964646585013928715746372059165799257570815329257096803510121519462824094839) (67729288342623007711190258402226410239524541142187744393854800095803047163601077311583395224656457391967161436953398223936205213322220461603278259486720000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G034082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (67729288342623007711190258402226410239524541142187744393854800095803047163601077311583395224656457391967161436953398223936205213322220461603278259486720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3307094157354639048397961836046211437476784235458385956731191410927883162285208853104657969953928583592146554538740147653135020181749045976722571264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-25589768820544516441580923883614583928039011442946205626335755201227634786101518851246964646585013928715746372059165799257570815329257096803510121519462824094839 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 67729288342623007711190258402226410239524541142187744393854800095803047163601077311583395224656457391967161436953398223936205213322220461603278259486720000000000) * (3307094157354639048397961836046211437476784235458385956731191410927883162285208853104657969953928583592146554538740147653135020181749045976722571264000000000000000000000 : Int) = (3335105551342622138177985476112583616154385335477349366877016556853332786798969184079744029950457588178123015475736516780045375211185906224548317427024708624220815039301 : Int) * 67729288342623007711190258402226410239524541142187744393854800095803047163601077311583395224656457391967161436953398223936205213322220461603278259486720000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P04LogY) * q11EdgeS000G034082P04LogP6) / ((1 : Rat) - (q11EdgeS000G034082P04LogY ^ 2))))) + ((q11EdgeS000G034082P04LogK : Rat) * L2.lo)) = N3.frac (3335105551342622138177985476112583616154385335477349366877016556853332786798969184079744029950457588178123015475736516780045375211185906224548317427024708624220815039301) (3307094157354639048397961836046211437476784235458385956731191410927883162285208853104657969953928583592146554538740147653135020181749045976722571264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (613091249006701682804213066308729941315098635463945821393109877567891098714967324279926670463343883452670087486690513781694551705224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1466001912177987179895893039009229658864167557190210917615904763978420934277079595488818078455767476016605225908082212639311801154160616052019009945600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (338646441713115038555951292011132051197622705710938721969274000479015235818005386557916976123282286959835807184766991119681026066611102308016391297433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-231640752222394937940664615941825368862270910840417419935753608556002132536200404697868799207727528516719485419566012998399860726446875928 : Int) * 1466001912177987179895893039009229658864167557190210917615904763978420934277079595488818078455767476016605225908082212639311801154160616052019009945600000000000 + (1017048485802281884767928246212617654947313309912413429782342653784793733601857683489951366520892713127037022090548137326066226748634738047902557834677 : Int) * 613091249006701682804213066308729941315098635463945821393109877567891098714967324279926670463343883452670087486690513781694551705224609375) * (338646441713115038555951292011132051197622705710938721969274000479015235818005386557916976123282286959835807184766991119681026066611102308016391297433600000000000 : Int) = (-127948843632846181767250388655290069889965700629072278952143771446695867881932889332176573460567538310926298395604724790454614632003688726148301629466332400853421 : Int) * 613091249006701682804213066308729941315098635463945821393109877567891098714967324279926670463343883452670087486690513781694551705224609375 * 1466001912177987179895893039009229658864167557190210917615904763978420934277079595488818078455767476016605225908082212639311801154160616052019009945600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P04LogY) * q11EdgeS000G034082P04LogP6) / ((1 : Rat) - (q11EdgeS000G034082P04LogY ^ 2))))) = N3.frac (-127948843632846181767250388655290069889965700629072278952143771446695867881932889332176573460567538310926298395604724790454614632003688726148301629466332400853421) (338646441713115038555951292011132051197622705710938721969274000479015235818005386557916976123282286959835807184766991119681026066611102308016391297433600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (338646441713115038555951292011132051197622705710938721969274000479015235818005386557916976123282286959835807184766991119681026066611102308016391297433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753551314779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (338646441713115038555951292011132051197622705710938721969274000479015235818005386557916976123282286959835807184766991119681026066611102308016391297433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-127948843632846181767250388655290069889965700629072278952143771446695867881932889332176573460567538310926298395604724790454614632003688726148301629466332400853421 : Int) * 753551314779 + (1 : Int) * 338646441713115038555951292011132051197622705710938721969274000479015235818005386557916976123282286959835807184766991119681026066611102308016391297433600000000000) * (338646441713115038555951292011132051197622705710938721969274000479015235818005386557916976123282286959835807184766991119681026066611102308016391297433600000000000 : Int) = (-127948843632396781129136668981694804065400474041382576915607131772669326811615891992243510244185089363910920279981325777823951021641522900776940224947932400853421 : Int) * 338646441713115038555951292011132051197622705710938721969274000479015235818005386557916976123282286959835807184766991119681026066611102308016391297433600000000000 * 753551314779 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P04LogY) * q11EdgeS000G034082P04LogP6) / ((1 : Rat) - (q11EdgeS000G034082P04LogY ^ 2))))) + ((q11EdgeS000G034082P04LogUp - q11EdgeS000G034082P04LogDown) / q11EdgeS000G034082P04LogDown)) = N3.frac (-127948843632396781129136668981694804065400474041382576915607131772669326811615891992243510244185089363910920279981325777823951021641522900776940224947932400853421) (338646441713115038555951292011132051197622705710938721969274000479015235818005386557916976123282286959835807184766991119681026066611102308016391297433600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G034082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (338646441713115038555951292011132051197622705710938721969274000479015235818005386557916976123282286959835807184766991119681026066611102308016391297433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3307094157354639048397961836046211437476784235458385956731191410927883162285208853104657969953928583592146554538740147653135020181749045976722571264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-127948843632396781129136668981694804065400474041382576915607131772669326811615891992243510244185089363910920279981325777823951021641522900776940224947932400853421 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 338646441713115038555951292011132051197622705710938721969274000479015235818005386557916976123282286959835807184766991119681026066611102308016391297433600000000000) * (3307094157354639048397961836046211437476784235458385956731191410927883162285208853104657969953928583592146554538740147653135020181749045976722571264000000000000000000000 : Int) = (3335105555935647539344442930407547929161284610451672758658919776041718768857858346823389962180691875802963303879653194440041221591794271121813673235448575071845881275579 : Int) * 338646441713115038555951292011132051197622705710938721969274000479015235818005386557916976123282286959835807184766991119681026066611102308016391297433600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P04LogY) * q11EdgeS000G034082P04LogP6) / ((1 : Rat) - (q11EdgeS000G034082P04LogY ^ 2))))) + ((q11EdgeS000G034082P04LogUp - q11EdgeS000G034082P04LogDown) / q11EdgeS000G034082P04LogDown)) + ((q11EdgeS000G034082P04LogK : Rat) * L2.hi)) = N3.frac (3335105555935647539344442930407547929161284610451672758658919776041718768857858346823389962180691875802963303879653194440041221591794271121813673235448575071845881275579) (3307094157354639048397961836046211437476784235458385956731191410927883162285208853104657969953928583592146554538740147653135020181749045976722571264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3307094157354639048397961836046211437476784235458385956731191410927883162285208853104657969953928583592146554538740147653135020181749045976722571264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1108824593157 : Int) * 3307094157354639048397961836046211437476784235458385956731191410927883162285208853104657969953928583592146554538740147653135020181749045976722571264000000000000000000000 ≤ (3335105551342622138177985476112583616154385335477349366877016556853332786798969184079744029950457588178123015475736516780045375211185906224548317427024708624220815039301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 851027229714740167080041823421167016628142476445970194307929615837659123834993084443327678383922021358840580482481544974825414490518290486146231541133843523263923224576 rfl
  have hInt115 : (3335105551342622138177985476112583616154385335477349366877016556853332786798969184079744029950457588178123015475736516780045375211185906224548317427024708624220815039301 : Int) * 1099511627776 < ((1108824593157 : Int)+1) * 3307094157354639048397961836046211437476784235458385956731191410927883162285208853104657969953928583592146554538740147653135020181749045976722571264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2456066927639898881317920012625044420848641759012415762423261795090224038450215768661330291570006562233305974056258602678309605691230755490576339722866156476736076775423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P04LogY) * q11EdgeS000G034082P04LogP6) / ((1 : Rat) - (q11EdgeS000G034082P04LogY ^ 2))))) + ((q11EdgeS000G034082P04LogK : Rat) * L2.lo))) = N3.frac (1108824593157) 1099511627776 := root129_rdn_cert (1108824593157 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3307094157354639048397961836046211437476784235458385956731191410927883162285208853104657969953928583592146554538740147653135020181749045976722571264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1108824594685 : Int)-1) * 3307094157354639048397961836046211437476784235458385956731191410927883162285208853104657969953928583592146554538740147653135020181749045976722571264000000000000000000000 < (3335105555935647539344442930407547929161284610451672758658919776041718768857858346823389962180691875802963303879653194440041221591794271121813673235448575071845881275579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003084202227957966697652414901692935071148033844403974895433856709625532952987541096491146970893191166775027642203809979190926313735459962721722209001070313105526882303 rfl
  have hInt119 : (3335105555935647539344442930407547929161284610451672758658919776041718768857858346823389962180691875802963303879653194440041221591794271121813673235448575071845881275579 : Int) * 1099511627776 ≤ (1108824594685 : Int) * 3307094157354639048397961836046211437476784235458385956731191410927883162285208853104657969953928583592146554538740147653135020181749045976722571264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2304009955126681081700309421144518502405636201613981981835757554218257629332221312008166822983035392425371526896536337673944093868013586014000849054998929686894473117696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P04LogY) * q11EdgeS000G034082P04LogP6) / ((1 : Rat) - (q11EdgeS000G034082P04LogY ^ 2))))) + ((q11EdgeS000G034082P04LogUp - q11EdgeS000G034082P04LogDown) / q11EdgeS000G034082P04LogDown)) + ((q11EdgeS000G034082P04LogK : Rat) * L2.hi))) = N3.frac (1108824594685) 1099511627776 := root129_rup_cert (1108824594685 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G034082P04LogPositive.lo = N3.frac (1108824593157) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G034082P04LogPositive.hi = N3.frac (1108824594685) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1108824593157 : Int) * 1099511627776 = (1108824593157 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P04LogY) * q11EdgeS000G034082P04LogP6) / ((1 : Rat) - (q11EdgeS000G034082P04LogY ^ 2))))) + ((q11EdgeS000G034082P04LogK : Rat) * L2.lo))) = q11EdgeS000G034082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1108824594685 : Int) * 1099511627776 = (1108824594685 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G034082P04LogY * q11EdgeS000G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P04LogY) * q11EdgeS000G034082P04LogP6) / ((1 : Rat) - (q11EdgeS000G034082P04LogY ^ 2))))) + ((q11EdgeS000G034082P04LogUp - q11EdgeS000G034082P04LogDown) / q11EdgeS000G034082P04LogDown)) + ((q11EdgeS000G034082P04LogK : Rat) * L2.hi))) = q11EdgeS000G034082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G034082P04LogValue : QI := ⟨((1108824593157 : Rat) / 1099511627776), ((1108824594685 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G034082P04LogValue_exact : logI q11EdgeS000G034082P04LogArgument = q11EdgeS000G034082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G034082P04LogArgument q11EdgeS000G034082P04LogK q11EdgeS000G034082P04LogPositive q11EdgeS000G034082P04LogValue q11EdgeS000G034082P04LogK_exact q11EdgeS000G034082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P04LogArgument = N3.frac (4289446682791507844955050547611764576542041) (1564689893027194140345171817223076025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564689893027194140345171817223076025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564689893027194140345171817223076024999999 rfl
  have hInt7 : (0 : Int) * 1564689893027194140345171817223076025000000 < (4289446682791507844955050547611764576542041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4289446682791507844955050547611764576542040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G034082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P04LogPositive.lo = N3.frac (1108824593157) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G034082P04LogPositive.hi = N3.frac (1108824594685) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G034082P04LogValue.lo = N3.frac (1108824593157) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G034082P04LogValue.hi = N3.frac (1108824594685) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1108824593157 : Int) * 1099511627776 = (1108824593157 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G034082P04LogPositive.lo = q11EdgeS000G034082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1108824594685 : Int) * 1099511627776 = (1108824594685 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G034082P04LogPositive.hi = q11EdgeS000G034082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G034082P04AtanMagnitude : Rat := ((2069711739415079748571 : Rat) / 75762777925000000000)
def q11EdgeS000G034082P04AtanReduced : Rat := ((75762777925000000000 : Rat) / 2069711739415079748571)
def q11EdgeS000G034082P04AtanRatio : Rat := ((75762777925000000000 : Rat) / 2069711739415079748571)
def q11EdgeS000G034082P04AtanDown : Rat := ((40248143591 : Rat) / 1099511627776)
def q11EdgeS000G034082P04AtanUp : Rat := ((5031017949 : Rat) / 137438953472)
def q11EdgeS000G034082P04AtanIndex : Nat := 0
theorem q11EdgeS000G034082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G034082P04AtanArgument = q11EdgeS000G034082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G034082P04AtanArgument = N3.frac (2069711739415079748571) (75762777925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (0 : Int) * 75762777925000000000 ≤ (2069711739415079748571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2069711739415079748571 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G034082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G034082P04AtanMagnitude = N3.frac (2069711739415079748571) (75762777925000000000) := rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2069711739415079748571 : Int) * 75762777925000000000 = (2069711739415079748571 : Int) * 75762777925000000000 := rfl
  have hBridge11 : q11EdgeS000G034082P04AtanArgument = q11EdgeS000G034082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G034082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G034082P04AtanMagnitude = q11EdgeS000G034082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G034082P04AtanMagnitude = N3.frac (2069711739415079748571) (75762777925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (1 : Int) * 75762777925000000000 < (2069711739415079748571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1993948961490079748570 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G034082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2069711739415079748571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2069711739415079748571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 75762777925000000000 * (2069711739415079748571 : Int) = (75762777925000000000 : Int) * 1 * (2069711739415079748571 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G034082P04AtanMagnitude) = N3.frac (75762777925000000000) (2069711739415079748571) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G034082P04AtanReduced = N3.frac (75762777925000000000) (2069711739415079748571) := rfl
  have hInt14 : (2069711739415079748571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2069711739415079748571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (75762777925000000000 : Int) * 2069711739415079748571 = (75762777925000000000 : Int) * 2069711739415079748571 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G034082P04AtanMagnitude) = q11EdgeS000G034082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G034082P04AtanIndex_exact : atIdx q11EdgeS000G034082P04AtanReduced = q11EdgeS000G034082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G034082P04AtanReduced = N3.frac (75762777925000000000) (2069711739415079748571) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2069711739415079748571 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2069711739415079748570 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (75762777925000000000 : Int) * 8 < (1 : Int) * 2069711739415079748571 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1463609516015079748570 rfl
  have hBridge13 : q11EdgeS000G034082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G034082P04AtanIndex]
theorem q11EdgeS000G034082P04AtanRatio_exact : (q11EdgeS000G034082P04AtanReduced - (q11EdgeS000G034082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G034082P04AtanReduced * ((q11EdgeS000G034082P04AtanIndex : Rat) / 4)) = q11EdgeS000G034082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G034082P04AtanReduced = N3.frac (75762777925000000000) (2069711739415079748571) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G034082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G034082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G034082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G034082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2069711739415079748571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2069711739415079748571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((75762777925000000000 : Int) * 1 - (0 : Int) * 2069711739415079748571) * (2069711739415079748571 : Int) = (75762777925000000000 : Int) * 2069711739415079748571 * 1 := rfl
  have hBridge16 : (q11EdgeS000G034082P04AtanReduced - ((q11EdgeS000G034082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (75762777925000000000) (2069711739415079748571) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2069711739415079748571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75762777925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2069711739415079748571 * 1 := rfl
  have hBridge22 : (q11EdgeS000G034082P04AtanReduced * ((q11EdgeS000G034082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G034082P04AtanReduced * ((q11EdgeS000G034082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2069711739415079748571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2069711739415079748571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (75762777925000000000 : Int) * 1 * (2069711739415079748571 : Int) = (75762777925000000000 : Int) * 2069711739415079748571 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P04AtanReduced - ((q11EdgeS000G034082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P04AtanReduced * ((q11EdgeS000G034082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (75762777925000000000) (2069711739415079748571) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G034082P04AtanRatio = N3.frac (75762777925000000000) (2069711739415079748571) := rfl
  have hInt35 : (2069711739415079748571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2069711739415079748571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (75762777925000000000 : Int) * 2069711739415079748571 = (75762777925000000000 : Int) * 2069711739415079748571 := rfl
  have hBridge38 : ((q11EdgeS000G034082P04AtanReduced - ((q11EdgeS000G034082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P04AtanReduced * ((q11EdgeS000G034082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G034082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G034082P04AtanDown_exact : rdn q11EdgeS000G034082P04AtanRatio = q11EdgeS000G034082P04AtanDown := by
  have hBridge1 : q11EdgeS000G034082P04AtanRatio = N3.frac (75762777925000000000) (2069711739415079748571) := rfl
  have hInt2 : 0 < (2069711739415079748571 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40248143591 : Int) * 2069711739415079748571 ≤ (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1191845573598214941539 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 < ((40248143591 : Int)+1) * 2069711739415079748571 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 877866165816864807031 rfl
  have hBridge5 : (rdn q11EdgeS000G034082P04AtanRatio) = N3.frac (40248143591) 1099511627776 := root129_rdn_cert (40248143591 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P04AtanDown = N3.frac (40248143591) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40248143591 : Int) * 1099511627776 = (40248143591 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G034082P04AtanRatio) = q11EdgeS000G034082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G034082P04AtanUp_exact : rup q11EdgeS000G034082P04AtanRatio = q11EdgeS000G034082P04AtanUp := by
  have hBridge1 : q11EdgeS000G034082P04AtanRatio = N3.frac (75762777925000000000) (2069711739415079748571) := rfl
  have hInt2 : 0 < (2069711739415079748571 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40248143592 : Int)-1) * 2069711739415079748571 < (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1191845573598214941538 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 ≤ (40248143592 : Int) * 2069711739415079748571 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 877866165816864807032 rfl
  have hBridge5 : (rup q11EdgeS000G034082P04AtanRatio) = N3.frac (40248143592) 1099511627776 := root129_rup_cert (40248143592 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P04AtanUp = N3.frac (5031017949) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40248143592 : Int) * 137438953472 = (5031017949 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G034082P04AtanRatio) = q11EdgeS000G034082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G034082P04AtanH0 : Rat := ((8943502606672723930301541688300050055932839852875205728282756129984454946158180252116193317412220205731156391766502487978933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G034082P04AtanH1 : Rat := ((2465083460835853655888544490341063218162039426804919103317316504408799540075147186668443049620314747 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G034082P04AtanH2 : Rat := ((1223254320644061195815059162714655731956840278583245959596844788243101457493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G034082P04AtanH3 : Rat := ((144538034101249543197003821878633971855679945449055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G034082P04AtanH4 : Rat := ((13283604798198225132390407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G034082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P04AtanP1 : Rat := ((1619913062521754375281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G034082P04AtanP2 : Rat := ((2624118330128609299618911268968866583828961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G034082P04AtanP3 : Rat := ((4250843560578107564347019452329654250994073843272898163510313041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G034082P04AtanP4 : Rat := ((6885997010516960941093434503037992894173740217108447536996201552525497112707702339521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G034082P04AtanP5 : Rat := ((11154716505822175469430177656587606131718504154196427007374478492213948137226396261662803203815681511780401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G034082P04AtanP6 : Rat := ((18069670976508363234117834844215718776343808377986127356896048102770427291811867088388636790963300417247074678148106765814667681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G034082P04AtanH6_exact : hsum (-q11EdgeS000G034082P04AtanDown ^ 2) 6 0 = q11EdgeS000G034082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G034082P04AtanDown = N3.frac (40248143591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40248143591 : Int) * (40248143591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1619913062521754375281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P04AtanDown ^ 2) = (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) := pow_two q11EdgeS000G034082P04AtanDown
  have hBridge8 : (q11EdgeS000G034082P04AtanDown ^ 2) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P04AtanDown ^ 2)) = N3.frac (-1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G034082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G034082P04AtanH5_exact : hsum (-q11EdgeS000G034082P04AtanDown ^ 2) 5 1 = q11EdgeS000G034082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G034082P04AtanDown = N3.frac (40248143591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40248143591 : Int) * (40248143591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1619913062521754375281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P04AtanDown ^ 2) = (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) := pow_two q11EdgeS000G034082P04AtanDown
  have hBridge8 : (q11EdgeS000G034082P04AtanDown ^ 2) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P04AtanDown ^ 2)) = N3.frac (-1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1619913062521754375281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH6)) = q11EdgeS000G034082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P04AtanDown ^ 2) 5 0 q11EdgeS000G034082P04AtanH6 q11EdgeS000G034082P04AtanH5 q11EdgeS000G034082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0f4e2facb4753951 : q11EdgeS000G034082P04AtanH4 = N3.frac (13283604798198225132390407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G034082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P04AtanH4_exact : hsum (-q11EdgeS000G034082P04AtanDown ^ 2) 4 2 = q11EdgeS000G034082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G034082P04AtanDown = N3.frac (40248143591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40248143591 : Int) * (40248143591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1619913062521754375281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P04AtanDown ^ 2) = (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) := pow_two q11EdgeS000G034082P04AtanDown
  have hBridge8 : (q11EdgeS000G034082P04AtanDown ^ 2) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P04AtanDown ^ 2)) = N3.frac (-1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P04AtanH4 = N3.frac (13283604798198225132390407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f4e2facb4753951
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1619913062521754375281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1619913062521754375281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH5) = N3.frac (-1619913062521754375281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1619913062521754375281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283604798198225132390407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH5)) = N3.frac (13283604798198225132390407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283604798198225132390407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283604798198225132390407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH5)) = q11EdgeS000G034082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P04AtanDown ^ 2) 4 1 q11EdgeS000G034082P04AtanH5 q11EdgeS000G034082P04AtanH4 q11EdgeS000G034082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b44eb76b9e03b203 : q11EdgeS000G034082P04AtanH3 = N3.frac (144538034101249543197003821878633971855679945449055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G034082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P04AtanH3_exact : hsum (-q11EdgeS000G034082P04AtanDown ^ 2) 3 3 = q11EdgeS000G034082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G034082P04AtanDown = N3.frac (40248143591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40248143591 : Int) * (40248143591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1619913062521754375281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P04AtanDown ^ 2) = (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) := pow_two q11EdgeS000G034082P04AtanDown
  have hBridge8 : (q11EdgeS000G034082P04AtanDown ^ 2) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P04AtanDown ^ 2)) = N3.frac (-1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P04AtanH3 = N3.frac (144538034101249543197003821878633971855679945449055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b44eb76b9e03b203
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P04AtanH4 = N3.frac (13283604798198225132390407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f4e2facb4753951
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1619913062521754375281 : Int) * (13283604798198225132390407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-21518284929977957880139508611149584322482329367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH4) = N3.frac (-21518284929977957880139508611149584322482329367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-21518284929977957880139508611149584322482329367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144538034101249543197003821878633971855679945449055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH4)) = N3.frac (144538034101249543197003821878633971855679945449055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144538034101249543197003821878633971855679945449055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144538034101249543197003821878633971855679945449055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH4)) = q11EdgeS000G034082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P04AtanDown ^ 2) 3 2 q11EdgeS000G034082P04AtanH4 q11EdgeS000G034082P04AtanH3 q11EdgeS000G034082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5ce292ab23d35d50 : q11EdgeS000G034082P04AtanH2 = N3.frac (1223254320644061195815059162714655731956840278583245959596844788243101457493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G034082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P04AtanH2_exact : hsum (-q11EdgeS000G034082P04AtanDown ^ 2) 2 4 = q11EdgeS000G034082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G034082P04AtanDown = N3.frac (40248143591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40248143591 : Int) * (40248143591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1619913062521754375281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P04AtanDown ^ 2) = (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) := pow_two q11EdgeS000G034082P04AtanDown
  have hBridge8 : (q11EdgeS000G034082P04AtanDown ^ 2) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P04AtanDown ^ 2)) = N3.frac (-1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P04AtanH2 = N3.frac (1223254320644061195815059162714655731956840278583245959596844788243101457493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5ce292ab23d35d50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P04AtanH3 = N3.frac (144538034101249543197003821878633971855679945449055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b44eb76b9e03b203
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1619913062521754375281 : Int) * (144538034101249543197003821878633971855679945449055 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-234139049471828917233201060037359902321212390311595676285661850536809455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH3) = N3.frac (-234139049471828917233201060037359902321212390311595676285661850536809455) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-234139049471828917233201060037359902321212390311595676285661850536809455 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223254320644061195815059162714655731956840278583245959596844788243101457493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH3)) = N3.frac (1223254320644061195815059162714655731956840278583245959596844788243101457493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223254320644061195815059162714655731956840278583245959596844788243101457493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223254320644061195815059162714655731956840278583245959596844788243101457493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH3)) = q11EdgeS000G034082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P04AtanDown ^ 2) 2 3 q11EdgeS000G034082P04AtanH3 q11EdgeS000G034082P04AtanH2 q11EdgeS000G034082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4fc843ce06708133 : q11EdgeS000G034082P04AtanH1 = N3.frac (2465083460835853655888544490341063218162039426804919103317316504408799540075147186668443049620314747) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G034082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P04AtanH1_exact : hsum (-q11EdgeS000G034082P04AtanDown ^ 2) 1 5 = q11EdgeS000G034082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G034082P04AtanDown = N3.frac (40248143591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40248143591 : Int) * (40248143591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1619913062521754375281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P04AtanDown ^ 2) = (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) := pow_two q11EdgeS000G034082P04AtanDown
  have hBridge8 : (q11EdgeS000G034082P04AtanDown ^ 2) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P04AtanDown ^ 2)) = N3.frac (-1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P04AtanH1 = N3.frac (2465083460835853655888544490341063218162039426804919103317316504408799540075147186668443049620314747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4fc843ce06708133
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P04AtanH2 = N3.frac (1223254320644061195815059162714655731956840278583245959596844788243101457493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5ce292ab23d35d50
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1619913062521754375281 : Int) * (1223254320644061195815059162714655731956840278583245959596844788243101457493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1981565652797489277705580284769474204084296517014845971516552625864243201492648608078160791430533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH2) = N3.frac (-1981565652797489277705580284769474204084296517014845971516552625864243201492648608078160791430533) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1981565652797489277705580284769474204084296517014845971516552625864243201492648608078160791430533 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465083460835853655888544490341063218162039426804919103317316504408799540075147186668443049620314747 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH2)) = N3.frac (2465083460835853655888544490341063218162039426804919103317316504408799540075147186668443049620314747) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465083460835853655888544490341063218162039426804919103317316504408799540075147186668443049620314747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465083460835853655888544490341063218162039426804919103317316504408799540075147186668443049620314747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH2)) = q11EdgeS000G034082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P04AtanDown ^ 2) 1 4 q11EdgeS000G034082P04AtanH2 q11EdgeS000G034082P04AtanH1 q11EdgeS000G034082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_80c6db05f81c5a2c : q11EdgeS000G034082P04AtanH0 = N3.frac (8943502606672723930301541688300050055932839852875205728282756129984454946158180252116193317412220205731156391766502487978933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G034082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P04AtanH0_exact : hsum (-q11EdgeS000G034082P04AtanDown ^ 2) 0 6 = q11EdgeS000G034082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G034082P04AtanDown = N3.frac (40248143591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40248143591 : Int) * (40248143591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1619913062521754375281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P04AtanDown ^ 2) = (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) := pow_two q11EdgeS000G034082P04AtanDown
  have hBridge8 : (q11EdgeS000G034082P04AtanDown ^ 2) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P04AtanDown ^ 2)) = N3.frac (-1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P04AtanH0 = N3.frac (8943502606672723930301541688300050055932839852875205728282756129984454946158180252116193317412220205731156391766502487978933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_80c6db05f81c5a2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P04AtanH1 = N3.frac (2465083460835853655888544490341063218162039426804919103317316504408799540075147186668443049620314747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4fc843ce06708133
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1619913062521754375281 : Int) * (2465083460835853655888544490341063218162039426804919103317316504408799540075147186668443049620314747 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3993220898414332856218242690386088619590719278053743675478540428889064130174487275527831703457380194248099119067576568907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH1) = N3.frac (-3993220898414332856218242690386088619590719278053743675478540428889064130174487275527831703457380194248099119067576568907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3993220898414332856218242690386088619590719278053743675478540428889064130174487275527831703457380194248099119067576568907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943502606672723930301541688300050055932839852875205728282756129984454946158180252116193317412220205731156391766502487978933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH1)) = N3.frac (8943502606672723930301541688300050055932839852875205728282756129984454946158180252116193317412220205731156391766502487978933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943502606672723930301541688300050055932839852875205728282756129984454946158180252116193317412220205731156391766502487978933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943502606672723930301541688300050055932839852875205728282756129984454946158180252116193317412220205731156391766502487978933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P04AtanDown ^ 2)) * q11EdgeS000G034082P04AtanH1)) = q11EdgeS000G034082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P04AtanDown ^ 2) 0 5 q11EdgeS000G034082P04AtanH1 q11EdgeS000G034082P04AtanH0 q11EdgeS000G034082P04AtanH1_exact hBridge33
theorem q11EdgeS000G034082P04AtanP0_exact : (q11EdgeS000G034082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G034082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_da369d85d7847276 : q11EdgeS000G034082P04AtanP1 = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G034082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P04AtanP1_exact : (q11EdgeS000G034082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G034082P04AtanP1 = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da369d85d7847276
  have hBridge2 : q11EdgeS000G034082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P04AtanDown = N3.frac (40248143591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40248143591 : Int) * (40248143591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1619913062521754375281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P04AtanDown ^ 2) = (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) := pow_two q11EdgeS000G034082P04AtanDown
  have hBridge10 : (q11EdgeS000G034082P04AtanDown ^ 2) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1619913062521754375281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1619913062521754375281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P04AtanP0 * (q11EdgeS000G034082P04AtanDown ^ 2)) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1619913062521754375281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1619913062521754375281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P04AtanP0 * (q11EdgeS000G034082P04AtanDown ^ 2)) = q11EdgeS000G034082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P04AtanDown ^ 2) 0 q11EdgeS000G034082P04AtanP0 q11EdgeS000G034082P04AtanP1 q11EdgeS000G034082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d9e27db1f237cbf8 : q11EdgeS000G034082P04AtanP2 = N3.frac (2624118330128609299618911268968866583828961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G034082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P04AtanP2_exact : (q11EdgeS000G034082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G034082P04AtanP2 = N3.frac (2624118330128609299618911268968866583828961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9e27db1f237cbf8
  have hBridge2 : q11EdgeS000G034082P04AtanP1 = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da369d85d7847276
  have hBridge3 : q11EdgeS000G034082P04AtanDown = N3.frac (40248143591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40248143591 : Int) * (40248143591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1619913062521754375281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P04AtanDown ^ 2) = (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) := pow_two q11EdgeS000G034082P04AtanDown
  have hBridge10 : (q11EdgeS000G034082P04AtanDown ^ 2) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1619913062521754375281 : Int) * (1619913062521754375281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2624118330128609299618911268968866583828961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P04AtanP1 * (q11EdgeS000G034082P04AtanDown ^ 2)) = N3.frac (2624118330128609299618911268968866583828961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2624118330128609299618911268968866583828961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2624118330128609299618911268968866583828961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P04AtanP1 * (q11EdgeS000G034082P04AtanDown ^ 2)) = q11EdgeS000G034082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P04AtanDown ^ 2) 1 q11EdgeS000G034082P04AtanP1 q11EdgeS000G034082P04AtanP2 q11EdgeS000G034082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2688a428eb15f010 : q11EdgeS000G034082P04AtanP3 = N3.frac (4250843560578107564347019452329654250994073843272898163510313041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G034082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P04AtanP3_exact : (q11EdgeS000G034082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G034082P04AtanP3 = N3.frac (4250843560578107564347019452329654250994073843272898163510313041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2688a428eb15f010
  have hBridge2 : q11EdgeS000G034082P04AtanP2 = N3.frac (2624118330128609299618911268968866583828961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9e27db1f237cbf8
  have hBridge3 : q11EdgeS000G034082P04AtanDown = N3.frac (40248143591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40248143591 : Int) * (40248143591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1619913062521754375281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P04AtanDown ^ 2) = (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) := pow_two q11EdgeS000G034082P04AtanDown
  have hBridge10 : (q11EdgeS000G034082P04AtanDown ^ 2) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2624118330128609299618911268968866583828961 : Int) * (1619913062521754375281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4250843560578107564347019452329654250994073843272898163510313041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P04AtanP2 * (q11EdgeS000G034082P04AtanDown ^ 2)) = N3.frac (4250843560578107564347019452329654250994073843272898163510313041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4250843560578107564347019452329654250994073843272898163510313041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4250843560578107564347019452329654250994073843272898163510313041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P04AtanP2 * (q11EdgeS000G034082P04AtanDown ^ 2)) = q11EdgeS000G034082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P04AtanDown ^ 2) 2 q11EdgeS000G034082P04AtanP2 q11EdgeS000G034082P04AtanP3 q11EdgeS000G034082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fd569bdf59cba222 : q11EdgeS000G034082P04AtanP4 = N3.frac (6885997010516960941093434503037992894173740217108447536996201552525497112707702339521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G034082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P04AtanP4_exact : (q11EdgeS000G034082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G034082P04AtanP4 = N3.frac (6885997010516960941093434503037992894173740217108447536996201552525497112707702339521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fd569bdf59cba222
  have hBridge2 : q11EdgeS000G034082P04AtanP3 = N3.frac (4250843560578107564347019452329654250994073843272898163510313041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2688a428eb15f010
  have hBridge3 : q11EdgeS000G034082P04AtanDown = N3.frac (40248143591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40248143591 : Int) * (40248143591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1619913062521754375281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P04AtanDown ^ 2) = (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) := pow_two q11EdgeS000G034082P04AtanDown
  have hBridge10 : (q11EdgeS000G034082P04AtanDown ^ 2) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4250843560578107564347019452329654250994073843272898163510313041 : Int) * (1619913062521754375281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6885997010516960941093434503037992894173740217108447536996201552525497112707702339521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P04AtanP3 * (q11EdgeS000G034082P04AtanDown ^ 2)) = N3.frac (6885997010516960941093434503037992894173740217108447536996201552525497112707702339521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6885997010516960941093434503037992894173740217108447536996201552525497112707702339521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6885997010516960941093434503037992894173740217108447536996201552525497112707702339521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P04AtanP3 * (q11EdgeS000G034082P04AtanDown ^ 2)) = q11EdgeS000G034082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P04AtanDown ^ 2) 3 q11EdgeS000G034082P04AtanP3 q11EdgeS000G034082P04AtanP4 q11EdgeS000G034082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d0e550c6b9883520 : q11EdgeS000G034082P04AtanP5 = N3.frac (11154716505822175469430177656587606131718504154196427007374478492213948137226396261662803203815681511780401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G034082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P04AtanP5_exact : (q11EdgeS000G034082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G034082P04AtanP5 = N3.frac (11154716505822175469430177656587606131718504154196427007374478492213948137226396261662803203815681511780401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0e550c6b9883520
  have hBridge2 : q11EdgeS000G034082P04AtanP4 = N3.frac (6885997010516960941093434503037992894173740217108447536996201552525497112707702339521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fd569bdf59cba222
  have hBridge3 : q11EdgeS000G034082P04AtanDown = N3.frac (40248143591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40248143591 : Int) * (40248143591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1619913062521754375281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P04AtanDown ^ 2) = (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) := pow_two q11EdgeS000G034082P04AtanDown
  have hBridge10 : (q11EdgeS000G034082P04AtanDown ^ 2) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6885997010516960941093434503037992894173740217108447536996201552525497112707702339521 : Int) * (1619913062521754375281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11154716505822175469430177656587606131718504154196427007374478492213948137226396261662803203815681511780401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P04AtanP4 * (q11EdgeS000G034082P04AtanDown ^ 2)) = N3.frac (11154716505822175469430177656587606131718504154196427007374478492213948137226396261662803203815681511780401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11154716505822175469430177656587606131718504154196427007374478492213948137226396261662803203815681511780401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11154716505822175469430177656587606131718504154196427007374478492213948137226396261662803203815681511780401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P04AtanP4 * (q11EdgeS000G034082P04AtanDown ^ 2)) = q11EdgeS000G034082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P04AtanDown ^ 2) 4 q11EdgeS000G034082P04AtanP4 q11EdgeS000G034082P04AtanP5 q11EdgeS000G034082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d523e4ae0ac14be6 : q11EdgeS000G034082P04AtanP6 = N3.frac (18069670976508363234117834844215718776343808377986127356896048102770427291811867088388636790963300417247074678148106765814667681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G034082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P04AtanP6_exact : (q11EdgeS000G034082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G034082P04AtanP6 = N3.frac (18069670976508363234117834844215718776343808377986127356896048102770427291811867088388636790963300417247074678148106765814667681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d523e4ae0ac14be6
  have hBridge2 : q11EdgeS000G034082P04AtanP5 = N3.frac (11154716505822175469430177656587606131718504154196427007374478492213948137226396261662803203815681511780401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0e550c6b9883520
  have hBridge3 : q11EdgeS000G034082P04AtanDown = N3.frac (40248143591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40248143591 : Int) * (40248143591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1619913062521754375281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P04AtanDown ^ 2) = (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanDown) := pow_two q11EdgeS000G034082P04AtanDown
  have hBridge10 : (q11EdgeS000G034082P04AtanDown ^ 2) = N3.frac (1619913062521754375281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11154716505822175469430177656587606131718504154196427007374478492213948137226396261662803203815681511780401 : Int) * (1619913062521754375281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18069670976508363234117834844215718776343808377986127356896048102770427291811867088388636790963300417247074678148106765814667681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P04AtanP5 * (q11EdgeS000G034082P04AtanDown ^ 2)) = N3.frac (18069670976508363234117834844215718776343808377986127356896048102770427291811867088388636790963300417247074678148106765814667681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18069670976508363234117834844215718776343808377986127356896048102770427291811867088388636790963300417247074678148106765814667681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18069670976508363234117834844215718776343808377986127356896048102770427291811867088388636790963300417247074678148106765814667681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P04AtanP5 * (q11EdgeS000G034082P04AtanDown ^ 2)) = q11EdgeS000G034082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P04AtanDown ^ 2) 5 q11EdgeS000G034082P04AtanP5 q11EdgeS000G034082P04AtanP6 q11EdgeS000G034082P04AtanP5_exact hBridge19
def q11EdgeS000G034082P04AtanSeries : QI := ⟨((5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049 : Rat) / (45045 * 2 ^ 520)), ((5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G034082P04AtanShifted : QI := ⟨((5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049 : Rat) / (45045 * 2 ^ 520)), ((5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G034082P04AtanPositive : QI := ⟨((4524373319956164474654620749847816815443227500919563728837900681922412105865843083074737374622387368677737696073218913950561624974716224566925849110424022083701885832415530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4524373319958846572457012411137969451154333031953183406135240151342730550966964440832512623954150137929406020239262318994522839630984878664331452715174967366700800412969218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G034082P04AtanValue : QI := ⟨((421719661281 : Rat) / 274877906944), ((843439322563 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1bc470b68a4f1f7b : q11EdgeS000G034082P04AtanSeries.lo = N3.frac (5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_177503229ffce21e : q11EdgeS000G034082P04AtanSeries.hi = N3.frac (5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P04AtanSeries_exact : atser q11EdgeS000G034082P04AtanRatio = q11EdgeS000G034082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G034082P04AtanRatio q11EdgeS000G034082P04AtanDown q11EdgeS000G034082P04AtanUp q11EdgeS000G034082P04AtanH0 q11EdgeS000G034082P04AtanP6 q11EdgeS000G034082P04AtanSeries
    q11EdgeS000G034082P04AtanDown_exact q11EdgeS000G034082P04AtanUp_exact q11EdgeS000G034082P04AtanH0_exact q11EdgeS000G034082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P04AtanDown = N3.frac (40248143591) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G034082P04AtanUp = N3.frac (5031017949) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G034082P04AtanH0 = N3.frac (8943502606672723930301541688300050055932839852875205728282756129984454946158180252116193317412220205731156391766502487978933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_80c6db05f81c5a2c
  have hBridge7 : q11EdgeS000G034082P04AtanP6 = N3.frac (18069670976508363234117834844215718776343808377986127356896048102770427291811867088388636790963300417247074678148106765814667681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d523e4ae0ac14be6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (40248143591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40248143591 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G034082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (40248143591 : Int) * (8943502606672723930301541688300050055932839852875205728282756129984454946158180252116193317412220205731156391766502487978933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (359959377119846587489878325799372979343672519850928594355590098568849803270844612586433130255521679378379143598295642280034846766968403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanH0) = N3.frac (359959377119846587489878325799372979343672519850928594355590098568849803270844612586433130255521679378379143598295642280034846766968403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40248143591 : Int) * (18069670976508363234117834844215718776343808377986127356896048102770427291811867088388636790963300417247074678148106765814667681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (727270712104633791259159767024017365089560413580974457266365448100747282549269285131272942375436366404630474570805111075307354918834982471 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanP6) = N3.frac (727270712104633791259159767024017365089560413580974457266365448100747282549269285131272942375436366404630474570805111075307354918834982471) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (727270712104633791259159767024017365089560413580974457266365448100747282549269285131272942375436366404630474570805111075307354918834982471 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (727270712104633791259159767024017365089560413580974457266365448100747282549269285131272942375436366404630474570805111075307354918834982471 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanP6) / (13 : Rat)) = N3.frac (727270712104633791259159767024017365089560413580974457266365448100747282549269285131272942375436366404630474570805111075307354918834982471) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((359959377119846587489878325799372979343672519850928594355590098568849803270844612586433130255521679378379143598295642280034846766968403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (727270712104633791259159767024017365089560413580974457266365448100747282549269285131272942375436366404630474570805111075307354918834982471 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanH0) - ((q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanP6) / (13 : Rat))) = N3.frac (5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((359959377119846587489878325799372979343672519850928594355590098568849803270844612586433130255521679378379143598295642280034846766968403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (727270712104633791259159767024017365089560413580974457266365448100747282549269285131272942375436366404630474570805111075307354918834982471 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5657134405163565116212191279642078223006450246560769793804521511866451509398338496973288693193028731381067279250773863399436013496312968097076949410260626702079 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanH0) + ((q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanP6) / (13 : Rat))) = N3.frac (5657134405163565116212191279642078223006450246560769793804521511866451509398338496973288693193028731381067279250773863399436013496312968097076949410260626702079) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5031017949 : Int) * 1099511627776 - (40248143591 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G034082P04AtanUp - q11EdgeS000G034082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5657134405163565116212191279642078223006450246560769793804521511866451509398338496973288693193028731381067279250773863399436013496312968097076949410260626702079 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanH0) + ((q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P04AtanUp - q11EdgeS000G034082P04AtanDown)) = N3.frac (5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G034082P04AtanSeries.lo = N3.frac (5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bc470b68a4f1f7b
  have hBridge52 : q11EdgeS000G034082P04AtanSeries.hi = N3.frac (5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_177503229ffce21e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanH0) - ((q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanP6) / (13 : Rat))) = q11EdgeS000G034082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanH0) + ((q11EdgeS000G034082P04AtanDown * q11EdgeS000G034082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P04AtanUp - q11EdgeS000G034082P04AtanDown)) = q11EdgeS000G034082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7cd6c610212eebe5 : q11EdgeS000G034082P04AtanShifted.lo = N3.frac (5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_246a8bc162325de5 : q11EdgeS000G034082P04AtanShifted.hi = N3.frac (5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P04AtanShifted_exact : atanS q11EdgeS000G034082P04AtanReduced = q11EdgeS000G034082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G034082P04AtanReduced q11EdgeS000G034082P04AtanRatio q11EdgeS000G034082P04AtanIndex q11EdgeS000G034082P04AtanSeries q11EdgeS000G034082P04AtanShifted
    q11EdgeS000G034082P04AtanIndex_exact q11EdgeS000G034082P04AtanRatio_exact q11EdgeS000G034082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P04AtanSeries.lo = N3.frac (5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bc470b68a4f1f7b
  have hBridge5 : q11EdgeS000G034082P04AtanSeries.hi = N3.frac (5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_177503229ffce21e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G034082P04AtanSeries.lo) = N3.frac (5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G034082P04AtanSeries.hi) = N3.frac (5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G034082P04AtanShifted.lo = N3.frac (5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cd6c610212eebe5
  have hBridge17 : q11EdgeS000G034082P04AtanShifted.hi = N3.frac (5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_246a8bc162325de5
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G034082P04AtanSeries.lo) = q11EdgeS000G034082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G034082P04AtanSeries.hi) = q11EdgeS000G034082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G034082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_72860ebc409d496b : q11EdgeS000G034082P04AtanPositive.lo = N3.frac (4524373319956164474654620749847816815443227500919563728837900681922412105865843083074737374622387368677737696073218913950561624974716224566925849110424022083701885832415530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6cefda46c0f5d2c4 : q11EdgeS000G034082P04AtanPositive.hi = N3.frac (4524373319958846572457012411137969451154333031953183406135240151342730550966964440832512623954150137929406020239262318994522839630984878664331452715174967366700800412969218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P04AtanPositive_exact : atanP q11EdgeS000G034082P04AtanMagnitude = q11EdgeS000G034082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G034082P04AtanMagnitude q11EdgeS000G034082P04AtanReduced q11EdgeS000G034082P04AtanShifted q11EdgeS000G034082P04AtanPositive
    q11EdgeS000G034082P04AtanReduced_exact q11EdgeS000G034082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P04AtanMagnitude = N3.frac (2069711739415079748571) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (1 : Int) * 75762777925000000000 < (2069711739415079748571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1993948961490079748570 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G034082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G034082P04AtanShifted.lo = N3.frac (5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cd6c610212eebe5
  have hBridge24 : q11EdgeS000G034082P04AtanShifted.hi = N3.frac (5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_246a8bc162325de5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5657134405304184279661175149704662270222483422803215397140865137356902234644663366948425035551347919793562275091668267511799774824638422161550490221882467679999 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4524373319956164474654620749847816815443227500919563728837900681922412105865843083074737374622387368677737696073218913950561624974716224566925849110424022083701885832415530557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P04AtanShifted.hi) = N3.frac (4524373319956164474654620749847816815443227500919563728837900681922412105865843083074737374622387368677737696073218913950561624974716224566925849110424022083701885832415530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5657134405163565111172205244756966049580473061084329453733867845750298520542425941635110025126592585421345788588999844215346824720633548345196979822734198178049 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4524373319958846572457012411137969451154333031953183406135240151342730550966964440832512623954150137929406020239262318994522839630984878664331452715174967366700800412969218499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P04AtanShifted.lo) = N3.frac (4524373319958846572457012411137969451154333031953183406135240151342730550966964440832512623954150137929406020239262318994522839630984878664331452715174967366700800412969218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G034082P04AtanPositive.lo = N3.frac (4524373319956164474654620749847816815443227500919563728837900681922412105865843083074737374622387368677737696073218913950561624974716224566925849110424022083701885832415530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72860ebc409d496b
  have hBridge46 : q11EdgeS000G034082P04AtanPositive.hi = N3.frac (4524373319958846572457012411137969451154333031953183406135240151342730550966964440832512623954150137929406020239262318994522839630984878664331452715174967366700800412969218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6cefda46c0f5d2c4
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4524373319956164474654620749847816815443227500919563728837900681922412105865843083074737374622387368677737696073218913950561624974716224566925849110424022083701885832415530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4524373319956164474654620749847816815443227500919563728837900681922412105865843083074737374622387368677737696073218913950561624974716224566925849110424022083701885832415530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P04AtanShifted.hi) = q11EdgeS000G034082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4524373319958846572457012411137969451154333031953183406135240151342730550966964440832512623954150137929406020239262318994522839630984878664331452715174967366700800412969218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4524373319958846572457012411137969451154333031953183406135240151342730550966964440832512623954150137929406020239262318994522839630984878664331452715174967366700800412969218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P04AtanShifted.lo) = q11EdgeS000G034082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G034082P04AtanValue_exact : atanI q11EdgeS000G034082P04AtanArgument = q11EdgeS000G034082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G034082P04AtanArgument q11EdgeS000G034082P04AtanMagnitude q11EdgeS000G034082P04AtanPositive q11EdgeS000G034082P04AtanValue
    q11EdgeS000G034082P04AtanMagnitude_exact q11EdgeS000G034082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P04AtanArgument = N3.frac (2069711739415079748571) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (0 : Int) * 75762777925000000000 ≤ (2069711739415079748571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2069711739415079748571 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G034082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P04AtanPositive.lo = N3.frac (4524373319956164474654620749847816815443227500919563728837900681922412105865843083074737374622387368677737696073218913950561624974716224566925849110424022083701885832415530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72860ebc409d496b
  have hBridge10 : q11EdgeS000G034082P04AtanPositive.hi = N3.frac (4524373319958846572457012411137969451154333031953183406135240151342730550966964440832512623954150137929406020239262318994522839630984878664331452715174967366700800412969218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6cefda46c0f5d2c4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1686878645124 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4524373319956164474654620749847816815443227500919563728837900681922412105865843083074737374622387368677737696073218913950561624974716224566925849110424022083701885832415530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 535662597407248806580946915954603934184715920519994933669149897196108656605814061035869614393925586723835303303459057920671018781172793822699467254727849920112748749737951232 rfl
  have hInt13 : (4524373319956164474654620749847816815443227500919563728837900681922412105865843083074737374622387368677737696073218913950561624974716224566925849110424022083701885832415530557 : Int) * 1099511627776 < ((1686878645124 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2413335001246385404113935681917380142047256898760202135176347296321698280575157245458468411782481468453398510427059810051532807641015356779044203250540988479887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G034082P04AtanPositive.lo) = N3.frac (1686878645124) 1099511627776 := root129_rdn_cert (1686878645124 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1686878645126 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4524373319958846572457012411137969451154333031953183406135240151342730550966964440832512623954150137929406020239262318994522839630984878664331452715174967366700800412969218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 535662719315702486910637048297009565244798267741350241210161405089538710595552667672270267592839039011023474928424155672563381362111921184480971934304560825878453218101428223 rfl
  have hInt17 : (4524373319958846572457012411137969451154333031953183406135240151342730550966964440832512623954150137929406020239262318994522839630984878664331452715174967366700800412969218499 : Int) * 1099511627776 ≤ (1686878645126 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2413334879337931723784245549574974510987174551538846827635335788428268226585418638822067758583568016166210338802094712299640445060076229417262698570964277574121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G034082P04AtanPositive.hi) = N3.frac (1686878645126) 1099511627776 := root129_rup_cert (1686878645126 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G034082P04AtanValue.lo = N3.frac (421719661281) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G034082P04AtanValue.hi = N3.frac (843439322563) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686878645124 : Int) * 274877906944 = (421719661281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G034082P04AtanPositive.lo) = q11EdgeS000G034082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686878645126 : Int) * 549755813888 = (843439322563 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G034082P04AtanPositive.hi) = q11EdgeS000G034082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G034082P04 : EV := ⟨⟨((-799756452487 : Rat) / 1099511627776), ((-399878225611 : Rat) / 549755813888)⟩, ⟨((1108824593157 : Rat) / 2199023255552), ((1108824594685 : Rat) / 2199023255552)⟩, ⟨((421719661281 : Rat) / 274877906944), ((843439322563 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G034082P04AtU_exact : edge q11EdgeS000G034082P04U q11EdgeS000G034082Y = q11EdgeS000G034082P04 := by
  refine q11Edge082_exact q11EdgeS000G034082P04U q11EdgeS000G034082Y q11EdgeS000G034082P04LogArgument q11EdgeS000G034082P04AtanArgument q11EdgeS000G034082P04LogValue q11EdgeS000G034082P04AtanValue q11EdgeS000G034082P04
    q11EdgeS000G034082P04LogArgument_exact q11EdgeS000G034082P04AtanArgument_exact q11EdgeS000G034082P04LogValue_exact q11EdgeS000G034082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P04U = N3.frac (2069711739415079748571) (1250875650505354645000) := rfl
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
  have hInt18 : (0 : Int) * 1250875650505354645000 ≤ (2069711739415079748571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2069711739415079748571 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G034082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250175130101070929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250175130101070928 rfl
  have hInt22 : (0 : Int) * 250175130101070929 ≤ (15152555585000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15152555585000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G034082P04LogValue.lo = N3.frac (1108824593157) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G034082P04LogValue.hi = N3.frac (1108824594685) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1108824593157 : Int) * (2199023255552 : Int) = (1108824593157 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P04LogValue.lo) = N3.frac (1108824593157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1108824594685 : Int) * (2199023255552 : Int) = (1108824594685 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P04LogValue.hi) = N3.frac (1108824594685) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G034082P04AtanValue.lo = N3.frac (421719661281) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G034082P04AtanValue.hi = N3.frac (843439322563) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1108824593157 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090198662395 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1090198662395) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (550140929053002145091245047808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2069711739415079748571 : Int) * (-1090198662395 : Int) * (550140929053002145091245047808000 : Int) = (-451279393970709748316871422537509 : Int) * 1250875650505354645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P04LogValue.lo) - (1 : Rat))) = N3.frac (-451279393970709748316871422537509) (550140929053002145091245047808000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074494002056644814631337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15152555585000000 : Int) * (421719661281 : Int) * (1074494002056644814631337984 : Int) = (99845790763245700068515625 : Int) * 250175130101070929 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G034082Y * q11EdgeS000G034082P04AtanValue.lo) = N3.frac (99845790763245700068515625) (1074494002056644814631337984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (550140929053002145091245047808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074494002056644814631337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (550140929053002145091245047808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-451279393970709748316871422537509 : Int) * 1074494002056644814631337984 + (99845790763245700068515625 : Int) * 550140929053002145091245047808000) * (550140929053002145091245047808000 : Int) = (-400158349099927949881791422537509 : Int) * 550140929053002145091245047808000 * 1074494002056644814631337984 := rfl
  have hBridge57 : ((q11EdgeS000G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P04AtanValue.lo)) = N3.frac (-400158349099927949881791422537509) (550140929053002145091245047808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1108824594685 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090198660867 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1090198660867) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2069711739415079748571 : Int) * (-1090198660867 : Int) * (2750704645265010725456225239040000 : Int) = (-2256396966691029203758115256871057 : Int) * 1250875650505354645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2256396966691029203758115256871057) (2750704645265010725456225239040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15152555585000000 : Int) * (843439322563 : Int) * (2148988004113289629262675968 : Int) = (199691581526728158818046875 : Int) * 250175130101070929 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G034082Y * q11EdgeS000G034082P04AtanValue.hi) = N3.frac (199691581526728158818046875) (2148988004113289629262675968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2256396966691029203758115256871057 : Int) * 2148988004113289629262675968 + (199691581526728158818046875 : Int) * 2750704645265010725456225239040000) * (2750704645265010725456225239040000 : Int) = (-2000791742336817160471015256871057 : Int) * 2750704645265010725456225239040000 * 2148988004113289629262675968 := rfl
  have hBridge77 : ((q11EdgeS000G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P04AtanValue.hi)) = N3.frac (-2000791742336817160471015256871057) (2750704645265010725456225239040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (550140929053002145091245047808000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-799756452487 : Int) * 550140929053002145091245047808000 ≤ (-400158349099927949881791422537509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312703296528366579801662492246016 rfl
  have hInt80 : (-400158349099927949881791422537509 : Int) * 1099511627776 < ((-799756452487 : Int)+1) * 550140929053002145091245047808000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237437632524635565289582555561983 rfl
  have hBridge81 : (rdn ((q11EdgeS000G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P04AtanValue.lo))) = N3.frac (-799756452487) 1099511627776 := root129_rdn_cert (-799756452487 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2750704645265010725456225239040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-799756451222 : Int)-1) * 2750704645265010725456225239040000 < (-2000791742336817160471015256871057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2233057997527256858368624734240767 rfl
  have hInt84 : (-2000791742336817160471015256871057 : Int) * 1099511627776 ≤ (-799756451222 : Int) * 2750704645265010725456225239040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517646647737753867087600504799232 rfl
  have hBridge85 : (rup ((q11EdgeS000G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P04AtanValue.hi))) = N3.frac (-799756451222) 1099511627776 := root129_rup_cert (-799756451222 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G034082P04.g.lo = N3.frac (-799756452487) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-799756452487 : Int) * 1099511627776 = (-799756452487 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P04AtanValue.lo))) = q11EdgeS000G034082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G034082P04.g.hi = N3.frac (-399878225611) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-799756451222 : Int) * 549755813888 = (-399878225611 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P04AtanValue.hi))) = q11EdgeS000G034082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G034082P04.l.lo = N3.frac (1108824593157) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1108824593157 : Int) * 2199023255552 = (1108824593157 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P04LogValue.lo) = q11EdgeS000G034082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G034082P04.l.hi = N3.frac (1108824594685) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1108824594685 : Int) * 2199023255552 = (1108824594685 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P04LogValue.hi) = q11EdgeS000G034082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G034082P04.a.lo = N3.frac (421719661281) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (421719661281 : Int) * 274877906944 = (421719661281 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G034082P04AtanValue.lo = q11EdgeS000G034082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G034082P04.a.hi = N3.frac (843439322563) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (843439322563 : Int) * 549755813888 = (843439322563 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G034082P04AtanValue.hi = q11EdgeS000G034082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G034082P04_exact : edge (q11EdgeS000G034082X - pinnedEdge 4) q11EdgeS000G034082Y = q11EdgeS000G034082P04 := by
  rw [q11EdgeS000G034082P04U_exact]
  exact q11EdgeS000G034082P04AtU_exact

end Li2Lean.P0.Q11Data
end
