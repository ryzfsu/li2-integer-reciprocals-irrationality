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
def q11EdgeS000G034082P00U : Rat := ((2695149564667757071071 : Rat) / 1250875650505354645000)
def q11EdgeS000G034082P00LogArgument : Rat := ((7269571174447713321661369832053320545087041 : Rat) / 1564689893027194140345171817223076025000000)
def q11EdgeS000G034082P00AtanArgument : Rat := ((2695149564667757071071 : Rat) / 75762777925000000000)
theorem q11EdgeS000G034082P00U_exact : q11EdgeS000G034082X - pinnedEdge 0 = q11EdgeS000G034082P00U := by
  have hBridge1 : q11EdgeS000G034082X = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007868477294095732321 : Int) * 32 - (8 : Int) * 1250875650505354645000) * (1250875650505354645000 : Int) = (2695149564667757071071 : Int) * 1250875650505354645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G034082X - pinnedEdge 0) = N3.frac (2695149564667757071071) (1250875650505354645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G034082P00U = N3.frac (2695149564667757071071) (1250875650505354645000) := rfl
  have hInt9 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2695149564667757071071 : Int) * 1250875650505354645000 = (2695149564667757071071 : Int) * 1250875650505354645000 := rfl
  have hBridge12 : (q11EdgeS000G034082X - pinnedEdge 0) = q11EdgeS000G034082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G034082P00LogArgument_exact : q11EdgeS000G034082P00U ^ 2 + q11EdgeS000G034082Y ^ 2 = q11EdgeS000G034082P00LogArgument := by
  have hBridge1 : q11EdgeS000G034082P00U = N3.frac (2695149564667757071071) (1250875650505354645000) := rfl
  have hInt2 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2695149564667757071071 : Int) * (2695149564667757071071 : Int) * (1564689893027194140345171817223076025000000 : Int) = (7263831175928800454355744832053320545087041 : Int) * 1250875650505354645000 * 1250875650505354645000 := rfl
  have hBridge6 : (q11EdgeS000G034082P00U * q11EdgeS000G034082P00U) = N3.frac (7263831175928800454355744832053320545087041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P00U ^ 2) = (q11EdgeS000G034082P00U * q11EdgeS000G034082P00U) := pow_two q11EdgeS000G034082P00U
  have hBridge8 : (q11EdgeS000G034082P00U ^ 2) = N3.frac (7263831175928800454355744832053320545087041) (1564689893027194140345171817223076025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7263831175928800454355744832053320545087041 : Int) * 62587595721087765613806872688923041 + (229599940756514692225000000000000 : Int) * 1564689893027194140345171817223076025000000) * (1564689893027194140345171817223076025000000 : Int) = (7269571174447713321661369832053320545087041 : Int) * 1564689893027194140345171817223076025000000 * 62587595721087765613806872688923041 := rfl
  have hBridge21 : ((q11EdgeS000G034082P00U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = N3.frac (7269571174447713321661369832053320545087041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G034082P00LogArgument = N3.frac (7269571174447713321661369832053320545087041) (1564689893027194140345171817223076025000000) := rfl
  have hInt23 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7269571174447713321661369832053320545087041 : Int) * 1564689893027194140345171817223076025000000 = (7269571174447713321661369832053320545087041 : Int) * 1564689893027194140345171817223076025000000 := rfl
  have hBridge26 : ((q11EdgeS000G034082P00U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = q11EdgeS000G034082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G034082P00AtanArgument_exact : q11EdgeS000G034082P00U / q11EdgeS000G034082Y = q11EdgeS000G034082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G034082P00U = N3.frac (2695149564667757071071) (1250875650505354645000) := rfl
  have hBridge2 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15152555585000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2695149564667757071071 : Int) * 250175130101070929 * (75762777925000000000 : Int) = (2695149564667757071071 : Int) * 1250875650505354645000 * (15152555585000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G034082P00U / q11EdgeS000G034082Y) = N3.frac (2695149564667757071071) (75762777925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G034082P00AtanArgument = N3.frac (2695149564667757071071) (75762777925000000000) := rfl
  have hInt10 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2695149564667757071071 : Int) * 75762777925000000000 = (2695149564667757071071 : Int) * 75762777925000000000 := rfl
  have hBridge13 : (q11EdgeS000G034082P00U / q11EdgeS000G034082Y) = q11EdgeS000G034082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G034082P00LogK : Int := 2
def q11EdgeS000G034082P00LogDown : Rat := ((638543304241 : Rat) / 549755813888)
def q11EdgeS000G034082P00LogUp : Rat := ((1277086608483 : Rat) / 1099511627776)
def q11EdgeS000G034082P00LogY : Rat := ((88787490353 : Rat) / 1188299118129)
theorem q11EdgeS000G034082P00LogK_exact : logRed q11EdgeS000G034082P00LogArgument = q11EdgeS000G034082P00LogK := by
  have hBridge1 : q11EdgeS000G034082P00LogArgument = N3.frac (7269571174447713321661369832053320545087041) (1564689893027194140345171817223076025000000) := rfl
  have hInt2 : (1564689893027194140345171817223076025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-716793901402813300064075330668724788629439 : Int) * 7269571174447713321661369832053320545087041 + (3330234512844293704700665386423596498420294 : Int) * 1564689893027194140345171817223076025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G034082P00LogArgument.num = (7269571174447713321661369832053320545087041 : Int) ∧ q11EdgeS000G034082P00LogArgument.den = (1564689893027194140345171817223076025000000 : Nat) := N3.canonical hInt2 (-716793901402813300064075330668724788629439) (3330234512844293704700665386423596498420294) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7269571174447713321661369832053320545087041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7269571174447713321661369832053320545087041 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7269571174447713321661369832053320545087041 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (7269571174447713321661369832053320545087041 : Int) * 1 * (6258759572108776561380687268892304100000000 : Int) = (7269571174447713321661369832053320545087041 : Int) * 1564689893027194140345171817223076025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G034082P00LogArgument / pow2z (2 : Int)) = N3.frac (7269571174447713321661369832053320545087041) (6258759572108776561380687268892304100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (7269571174447713321661369832053320545087041 : Int) * 3 ≤ (4 : Int) * 6258759572108776561380687268892304100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3226324765091966280538639579409254764738877 rfl
  have hBridge42 : (q11EdgeS000G034082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6258759572108776561380687268892304100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6258759572108776561380687268892304099999999 rfl
  have hInt45 : (2 : Int) * 6258759572108776561380687268892304100000000 ≤ (7269571174447713321661369832053320545087041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9291194379125586842222734958375353435261123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G034082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G034082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G034082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7269571174447713321661369832053320545087041 : Int) - (Nat.log2 1564689893027194140345171817223076025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G034082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G034082P00LogDown_exact : rdn (q11EdgeS000G034082P00LogArgument / pow2z q11EdgeS000G034082P00LogK) = q11EdgeS000G034082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G034082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P00LogArgument = N3.frac (7269571174447713321661369832053320545087041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6258759572108776561380687268892304100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7269571174447713321661369832053320545087041 : Int) * 1 * (6258759572108776561380687268892304100000000 : Int) = (7269571174447713321661369832053320545087041 : Int) * 1564689893027194140345171817223076025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P00LogArgument / pow2z q11EdgeS000G034082P00LogK) = N3.frac (7269571174447713321661369832053320545087041) (6258759572108776561380687268892304100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6258759572108776561380687268892304100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277086608482 : Int) * 6258759572108776561380687268892304100000000 ≤ (7269571174447713321661369832053320545087041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1842352540896621174938388974972673313250816 rfl
  have hInt18 : (7269571174447713321661369832053320545087041 : Int) * 1099511627776 < ((1277086608482 : Int)+1) * 6258759572108776561380687268892304100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4416407031212155386442298293919630786749183 rfl
  have hBridge19 : (rdn (q11EdgeS000G034082P00LogArgument / pow2z q11EdgeS000G034082P00LogK)) = N3.frac (1277086608482) 1099511627776 := root129_rdn_cert (1277086608482 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P00LogDown = N3.frac (638543304241) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277086608482 : Int) * 549755813888 = (638543304241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G034082P00LogArgument / pow2z q11EdgeS000G034082P00LogK)) = q11EdgeS000G034082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P00LogUp_exact : rup (q11EdgeS000G034082P00LogArgument / pow2z q11EdgeS000G034082P00LogK) = q11EdgeS000G034082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G034082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P00LogArgument = N3.frac (7269571174447713321661369832053320545087041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6258759572108776561380687268892304100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7269571174447713321661369832053320545087041 : Int) * 1 * (6258759572108776561380687268892304100000000 : Int) = (7269571174447713321661369832053320545087041 : Int) * 1564689893027194140345171817223076025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P00LogArgument / pow2z q11EdgeS000G034082P00LogK) = N3.frac (7269571174447713321661369832053320545087041) (6258759572108776561380687268892304100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6258759572108776561380687268892304100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277086608483 : Int)-1) * 6258759572108776561380687268892304100000000 < (7269571174447713321661369832053320545087041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842352540896621174938388974972673313250815 rfl
  have hInt18 : (7269571174447713321661369832053320545087041 : Int) * 1099511627776 ≤ (1277086608483 : Int) * 6258759572108776561380687268892304100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4416407031212155386442298293919630786749184 rfl
  have hBridge19 : (rup (q11EdgeS000G034082P00LogArgument / pow2z q11EdgeS000G034082P00LogK)) = N3.frac (1277086608483) 1099511627776 := root129_rup_cert (1277086608483 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P00LogUp = N3.frac (1277086608483) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277086608483 : Int) * 1099511627776 = (1277086608483 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G034082P00LogArgument / pow2z q11EdgeS000G034082P00LogK)) = q11EdgeS000G034082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P00LogY_exact : logCoordinate q11EdgeS000G034082P00LogDown = q11EdgeS000G034082P00LogY := by
  have hBridge1 : q11EdgeS000G034082P00LogDown = N3.frac (638543304241) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((638543304241 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (88787490353 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G034082P00LogDown - (1 : Rat)) = N3.frac (88787490353) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((638543304241 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1188299118129 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G034082P00LogDown + (1 : Rat)) = N3.frac (1188299118129) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88787490353 : Int) * 549755813888 * (1188299118129 : Int) = (88787490353 : Int) * 549755813888 * (1188299118129 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G034082P00LogDown - (1 : Rat)) / (q11EdgeS000G034082P00LogDown + (1 : Rat))) = N3.frac (88787490353) (1188299118129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G034082P00LogDown = ((q11EdgeS000G034082P00LogDown - (1 : Rat)) / (q11EdgeS000G034082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G034082P00LogDown = N3.frac (88787490353) (1188299118129) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G034082P00LogY = N3.frac (88787490353) (1188299118129) := rfl
  have hInt23 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88787490353 : Int) * 1188299118129 = (88787490353 : Int) * 1188299118129 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G034082P00LogDown = q11EdgeS000G034082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G034082P00LogH0 : Rat := ((240594737126736461529559423359611858638465440516034423056286196164782574372831028769390296913239531179921952599107068281388 : Rat) / 240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265)
def q11EdgeS000G034082P00LogH1 : Rat := ((56880222577059496030452194164252610856503462673638179224067020833864631221454443034543225002770547 : Rat) / 170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665)
def q11EdgeS000G034082P00LogH2 : Rat := ((24184593222850305426594969128588088110021415093555841040568666473721742688 : Rat) / 120440588525468485928444257782370216560175005252920338746371477872306063065)
def q11EdgeS000G034082P00LogH3 : Rat := ((2447617516929832457007198762815383437755487518335 : Rat) / 17058911456519853790179357861523957773109020453093)
def q11EdgeS000G034082P00LogH4 : Rat := ((192636440760449465106772 : Rat) / 1725844748400861117896339)
def q11EdgeS000G034082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P00LogP1 : Rat := ((7883218443184068064609 : Rat) / 1412054794146159096460641)
def q11EdgeS000G034082P00LogP2 : Rat := ((62145133022957441772419849819982902998322881 : Rat) / 1993898741671151741709275594204098960493262130881)
def q11EdgeS000G034082P00LogP3 : Rat := ((489903658800705381744843398712602583251997623576464958878551018529 : Rat) / 2815494277218743826898696935172290776731363759159176749915177404807154721)
def q11EdgeS000G034082P00LogP4 : Rat := ((3862017558441075545100618730539774984688409062486729184479417200086929187409898728140161 : Rat) / 3975632192037802307078608251010553810034701125369470096381244475073084212711699497281264773836161)
def q11EdgeS000G034082P00LogP5 : Rat := ((30445128044603391163361700194057432086264579793049671014881719411350544618640983816521333392646773081355662049 : Rat) / 5613810496528782185982691687289216927495305845122935433557157489090395701424100373727354182252690995813510830555119039201)
def q11EdgeS000G034082P00LogP6 : Rat := ((240005594906317955635299515688068388728616753649325468094413400620623159804866486712876849378779574335923429900206305722343301323841 : Rat) / 7927008025051496714572568621276336470569856749297266119571902137121452253537178240793423511522813298043116615638781881127122799033747311632587841)
theorem q11EdgeS000G034082P00LogH6_exact : hsum (q11EdgeS000G034082P00LogY ^ 2) 6 0 = q11EdgeS000G034082P00LogH6 := by
  have hBridge1 : q11EdgeS000G034082P00LogY = N3.frac (88787490353) (1188299118129) := rfl
  have hInt2 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88787490353 : Int) * (88787490353 : Int) * (1412054794146159096460641 : Int) = (7883218443184068064609 : Int) * 1188299118129 * 1188299118129 := rfl
  have hBridge6 : (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) = N3.frac (7883218443184068064609) (1412054794146159096460641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P00LogY ^ 2) = (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) := pow_two q11EdgeS000G034082P00LogY
  have hBridge8 : (q11EdgeS000G034082P00LogY ^ 2) = N3.frac (7883218443184068064609) (1412054794146159096460641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G034082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G034082P00LogH5_exact : hsum (q11EdgeS000G034082P00LogY ^ 2) 5 1 = q11EdgeS000G034082P00LogH5 := by
  have hBridge1 : q11EdgeS000G034082P00LogY = N3.frac (88787490353) (1188299118129) := rfl
  have hInt2 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88787490353 : Int) * (88787490353 : Int) * (1412054794146159096460641 : Int) = (7883218443184068064609 : Int) * 1188299118129 * 1188299118129 := rfl
  have hBridge6 : (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) = N3.frac (7883218443184068064609) (1412054794146159096460641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P00LogY ^ 2) = (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) := pow_two q11EdgeS000G034082P00LogY
  have hBridge8 : (q11EdgeS000G034082P00LogY ^ 2) = N3.frac (7883218443184068064609) (1412054794146159096460641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7883218443184068064609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1412054794146159096460641 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH6)) = q11EdgeS000G034082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P00LogY ^ 2) 5 0 q11EdgeS000G034082P00LogH6 q11EdgeS000G034082P00LogH5 q11EdgeS000G034082P00LogH6_exact hBridge32
theorem q11EdgeS000G034082P00LogH4_exact : hsum (q11EdgeS000G034082P00LogY ^ 2) 4 2 = q11EdgeS000G034082P00LogH4 := by
  have hBridge1 : q11EdgeS000G034082P00LogY = N3.frac (88787490353) (1188299118129) := rfl
  have hInt2 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88787490353 : Int) * (88787490353 : Int) * (1412054794146159096460641 : Int) = (7883218443184068064609 : Int) * 1188299118129 * 1188299118129 := rfl
  have hBridge6 : (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) = N3.frac (7883218443184068064609) (1412054794146159096460641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P00LogY ^ 2) = (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) := pow_two q11EdgeS000G034082P00LogY
  have hBridge8 : (q11EdgeS000G034082P00LogY ^ 2) = N3.frac (7883218443184068064609) (1412054794146159096460641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P00LogH4 = N3.frac (192636440760449465106772) (1725844748400861117896339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15532602735607750061067051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7883218443184068064609 : Int) * (1 : Int) * (15532602735607750061067051 : Int) = (7883218443184068064609 : Int) * 1412054794146159096460641 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH5) = N3.frac (7883218443184068064609) (15532602735607750061067051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15532602735607750061067051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1725844748400861117896339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15532602735607750061067051 + (7883218443184068064609 : Int) * 9) * (1725844748400861117896339 : Int) = (192636440760449465106772 : Int) * 9 * 15532602735607750061067051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH5)) = N3.frac (192636440760449465106772) (1725844748400861117896339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1725844748400861117896339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1725844748400861117896339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (192636440760449465106772 : Int) * 1725844748400861117896339 = (192636440760449465106772 : Int) * 1725844748400861117896339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH5)) = q11EdgeS000G034082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P00LogY ^ 2) 4 1 q11EdgeS000G034082P00LogH5 q11EdgeS000G034082P00LogH4 q11EdgeS000G034082P00LogH5_exact hBridge32
theorem q11EdgeS000G034082P00LogH3_exact : hsum (q11EdgeS000G034082P00LogY ^ 2) 3 3 = q11EdgeS000G034082P00LogH3 := by
  have hBridge1 : q11EdgeS000G034082P00LogY = N3.frac (88787490353) (1188299118129) := rfl
  have hInt2 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88787490353 : Int) * (88787490353 : Int) * (1412054794146159096460641 : Int) = (7883218443184068064609 : Int) * 1188299118129 * 1188299118129 := rfl
  have hBridge6 : (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) = N3.frac (7883218443184068064609) (1412054794146159096460641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P00LogY ^ 2) = (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) := pow_two q11EdgeS000G034082P00LogY
  have hBridge8 : (q11EdgeS000G034082P00LogY ^ 2) = N3.frac (7883218443184068064609) (1412054794146159096460641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P00LogH3 = N3.frac (2447617516929832457007198762815383437755487518335) (17058911456519853790179357861523957773109020453093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P00LogH4 = N3.frac (192636440760449465106772) (1725844748400861117896339) := rfl
  have hInt19 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1725844748400861117896339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2436987350931407684311336837360565396158431493299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7883218443184068064609 : Int) * (192636440760449465106772 : Int) * (2436987350931407684311336837360565396158431493299 : Int) = (1518595142632110385123132207831148799579432148 : Int) * 1412054794146159096460641 * 1725844748400861117896339 := rfl
  have hBridge23 : ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH4) = N3.frac (1518595142632110385123132207831148799579432148) (2436987350931407684311336837360565396158431493299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2436987350931407684311336837360565396158431493299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17058911456519853790179357861523957773109020453093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2436987350931407684311336837360565396158431493299 + (1518595142632110385123132207831148799579432148 : Int) * 7) * (17058911456519853790179357861523957773109020453093 : Int) = (2447617516929832457007198762815383437755487518335 : Int) * 7 * 2436987350931407684311336837360565396158431493299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH4)) = N3.frac (2447617516929832457007198762815383437755487518335) (17058911456519853790179357861523957773109020453093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17058911456519853790179357861523957773109020453093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17058911456519853790179357861523957773109020453093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2447617516929832457007198762815383437755487518335 : Int) * 17058911456519853790179357861523957773109020453093 = (2447617516929832457007198762815383437755487518335 : Int) * 17058911456519853790179357861523957773109020453093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH4)) = q11EdgeS000G034082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P00LogY ^ 2) 3 2 q11EdgeS000G034082P00LogH4 q11EdgeS000G034082P00LogH3 q11EdgeS000G034082P00LogH4_exact hBridge32
theorem q11EdgeS000G034082P00LogH2_exact : hsum (q11EdgeS000G034082P00LogY ^ 2) 2 4 = q11EdgeS000G034082P00LogH2 := by
  have hBridge1 : q11EdgeS000G034082P00LogY = N3.frac (88787490353) (1188299118129) := rfl
  have hInt2 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88787490353 : Int) * (88787490353 : Int) * (1412054794146159096460641 : Int) = (7883218443184068064609 : Int) * 1188299118129 * 1188299118129 := rfl
  have hBridge6 : (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) = N3.frac (7883218443184068064609) (1412054794146159096460641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P00LogY ^ 2) = (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) := pow_two q11EdgeS000G034082P00LogY
  have hBridge8 : (q11EdgeS000G034082P00LogY ^ 2) = N3.frac (7883218443184068064609) (1412054794146159096460641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P00LogH2 = N3.frac (24184593222850305426594969128588088110021415093555841040568666473721742688) (120440588525468485928444257782370216560175005252920338746371477872306063065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P00LogH3 = N3.frac (2447617516929832457007198762815383437755487518335) (17058911456519853790179357861523957773109020453093) := rfl
  have hInt19 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17058911456519853790179357861523957773109020453093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24088117705093697185688851556474043312035001050584067749274295574461212613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7883218443184068064609 : Int) * (2447617516929832457007198762815383437755487518335 : Int) * (24088117705093697185688851556474043312035001050584067749274295574461212613 : Int) = (19295103551321648181223514422808959597282808594354658258874179852106015 : Int) * 1412054794146159096460641 * 17058911456519853790179357861523957773109020453093 := rfl
  have hBridge23 : ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH3) = N3.frac (19295103551321648181223514422808959597282808594354658258874179852106015) (24088117705093697185688851556474043312035001050584067749274295574461212613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24088117705093697185688851556474043312035001050584067749274295574461212613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (120440588525468485928444257782370216560175005252920338746371477872306063065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24088117705093697185688851556474043312035001050584067749274295574461212613 + (19295103551321648181223514422808959597282808594354658258874179852106015 : Int) * 5) * (120440588525468485928444257782370216560175005252920338746371477872306063065 : Int) = (24184593222850305426594969128588088110021415093555841040568666473721742688 : Int) * 5 * 24088117705093697185688851556474043312035001050584067749274295574461212613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH3)) = N3.frac (24184593222850305426594969128588088110021415093555841040568666473721742688) (120440588525468485928444257782370216560175005252920338746371477872306063065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (120440588525468485928444257782370216560175005252920338746371477872306063065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (120440588525468485928444257782370216560175005252920338746371477872306063065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24184593222850305426594969128588088110021415093555841040568666473721742688 : Int) * 120440588525468485928444257782370216560175005252920338746371477872306063065 = (24184593222850305426594969128588088110021415093555841040568666473721742688 : Int) * 120440588525468485928444257782370216560175005252920338746371477872306063065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH3)) = q11EdgeS000G034082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P00LogY ^ 2) 2 3 q11EdgeS000G034082P00LogH3 q11EdgeS000G034082P00LogH2 q11EdgeS000G034082P00LogH3_exact hBridge32
theorem q11EdgeS000G034082P00LogH1_exact : hsum (q11EdgeS000G034082P00LogY ^ 2) 1 5 = q11EdgeS000G034082P00LogH1 := by
  have hBridge1 : q11EdgeS000G034082P00LogY = N3.frac (88787490353) (1188299118129) := rfl
  have hInt2 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88787490353 : Int) * (88787490353 : Int) * (1412054794146159096460641 : Int) = (7883218443184068064609 : Int) * 1188299118129 * 1188299118129 := rfl
  have hBridge6 : (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) = N3.frac (7883218443184068064609) (1412054794146159096460641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P00LogY ^ 2) = (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) := pow_two q11EdgeS000G034082P00LogY
  have hBridge8 : (q11EdgeS000G034082P00LogY ^ 2) = N3.frac (7883218443184068064609) (1412054794146159096460641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P00LogH1 = N3.frac (56880222577059496030452194164252610856503462673638179224067020833864631221454443034543225002770547) (170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P00LogH2 = N3.frac (24184593222850305426594969128588088110021415093555841040568666473721742688) (120440588525468485928444257782370216560175005252920338746371477872306063065) := rfl
  have hInt19 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (120440588525468485928444257782370216560175005252920338746371477872306063065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7883218443184068064609 : Int) * (24184593222850305426594969128588088110021415093555841040568666473721742688 : Int) * (170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665 : Int) = (190652431335277948035002436879899120823465145221661183075201467081763743898727980717782857328992 : Int) * 1412054794146159096460641 * 120440588525468485928444257782370216560175005252920338746371477872306063065 := rfl
  have hBridge23 : ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH2) = N3.frac (190652431335277948035002436879899120823465145221661183075201467081763743898727980717782857328992) (170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665 + (190652431335277948035002436879899120823465145221661183075201467081763743898727980717782857328992 : Int) * 3) * (170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665 : Int) = (56880222577059496030452194164252610856503462673638179224067020833864631221454443034543225002770547 : Int) * 3 * 170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH2)) = N3.frac (56880222577059496030452194164252610856503462673638179224067020833864631221454443034543225002770547) (170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56880222577059496030452194164252610856503462673638179224067020833864631221454443034543225002770547 : Int) * 170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665 = (56880222577059496030452194164252610856503462673638179224067020833864631221454443034543225002770547 : Int) * 170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH2)) = q11EdgeS000G034082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P00LogY ^ 2) 1 4 q11EdgeS000G034082P00LogH2 q11EdgeS000G034082P00LogH1 q11EdgeS000G034082P00LogH2_exact hBridge32
theorem q11EdgeS000G034082P00LogH0_exact : hsum (q11EdgeS000G034082P00LogY ^ 2) 0 6 = q11EdgeS000G034082P00LogH0 := by
  have hBridge1 : q11EdgeS000G034082P00LogY = N3.frac (88787490353) (1188299118129) := rfl
  have hInt2 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88787490353 : Int) * (88787490353 : Int) * (1412054794146159096460641 : Int) = (7883218443184068064609 : Int) * 1188299118129 * 1188299118129 := rfl
  have hBridge6 : (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) = N3.frac (7883218443184068064609) (1412054794146159096460641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P00LogY ^ 2) = (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) := pow_two q11EdgeS000G034082P00LogY
  have hBridge8 : (q11EdgeS000G034082P00LogY ^ 2) = N3.frac (7883218443184068064609) (1412054794146159096460641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P00LogH0 = N3.frac (240594737126736461529559423359611858638465440516034423056286196164782574372831028769390296913239531179921952599107068281388) (240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P00LogH1 = N3.frac (56880222577059496030452194164252610856503462673638179224067020833864631221454443034543225002770547) (170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665) := rfl
  have hInt19 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7883218443184068064609 : Int) * (56880222577059496030452194164252610856503462673638179224067020833864631221454443034543225002770547 : Int) * (240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265 : Int) = (448399219671890240299834514462023406721801585775518398563348020360091589688957226609034672429971914566211514249198271123 : Int) * 1412054794146159096460641 * 170068710437172654247251575182118135207039992585249554122975458100348602432667145161476326436324665 := rfl
  have hBridge23 : ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH1) = N3.frac (448399219671890240299834514462023406721801585775518398563348020360091589688957226609034672429971914566211514249198271123) (240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265 + (448399219671890240299834514462023406721801585775518398563348020360091589688957226609034672429971914566211514249198271123 : Int) * 1) * (240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265 : Int) = (240594737126736461529559423359611858638465440516034423056286196164782574372831028769390296913239531179921952599107068281388 : Int) * 1 * 240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH1)) = N3.frac (240594737126736461529559423359611858638465440516034423056286196164782574372831028769390296913239531179921952599107068281388) (240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (240594737126736461529559423359611858638465440516034423056286196164782574372831028769390296913239531179921952599107068281388 : Int) * 240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265 = (240594737126736461529559423359611858638465440516034423056286196164782574372831028769390296913239531179921952599107068281388 : Int) * 240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P00LogY ^ 2) * q11EdgeS000G034082P00LogH1)) = q11EdgeS000G034082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P00LogY ^ 2) 0 5 q11EdgeS000G034082P00LogH1 q11EdgeS000G034082P00LogH0 q11EdgeS000G034082P00LogH1_exact hBridge32
theorem q11EdgeS000G034082P00LogP0_exact : (q11EdgeS000G034082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P00LogP0 := by
  have hBridge1 : q11EdgeS000G034082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G034082P00LogP1_exact : (q11EdgeS000G034082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P00LogP1 := by
  have hBridge1 : q11EdgeS000G034082P00LogP1 = N3.frac (7883218443184068064609) (1412054794146159096460641) := rfl
  have hBridge2 : q11EdgeS000G034082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P00LogY = N3.frac (88787490353) (1188299118129) := rfl
  have hInt4 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88787490353 : Int) * (88787490353 : Int) * (1412054794146159096460641 : Int) = (7883218443184068064609 : Int) * 1188299118129 * 1188299118129 := rfl
  have hBridge8 : (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) = N3.frac (7883218443184068064609) (1412054794146159096460641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P00LogY ^ 2) = (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) := pow_two q11EdgeS000G034082P00LogY
  have hBridge10 : (q11EdgeS000G034082P00LogY ^ 2) = N3.frac (7883218443184068064609) (1412054794146159096460641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7883218443184068064609 : Int) * (1412054794146159096460641 : Int) = (7883218443184068064609 : Int) * 1 * 1412054794146159096460641 := rfl
  have hBridge15 : (q11EdgeS000G034082P00LogP0 * (q11EdgeS000G034082P00LogY ^ 2)) = N3.frac (7883218443184068064609) (1412054794146159096460641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7883218443184068064609 : Int) * 1412054794146159096460641 = (7883218443184068064609 : Int) * 1412054794146159096460641 := rfl
  have hBridge19 : (q11EdgeS000G034082P00LogP0 * (q11EdgeS000G034082P00LogY ^ 2)) = q11EdgeS000G034082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P00LogY ^ 2) 0 q11EdgeS000G034082P00LogP0 q11EdgeS000G034082P00LogP1 q11EdgeS000G034082P00LogP0_exact hBridge19
theorem q11EdgeS000G034082P00LogP2_exact : (q11EdgeS000G034082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P00LogP2 := by
  have hBridge1 : q11EdgeS000G034082P00LogP2 = N3.frac (62145133022957441772419849819982902998322881) (1993898741671151741709275594204098960493262130881) := rfl
  have hBridge2 : q11EdgeS000G034082P00LogP1 = N3.frac (7883218443184068064609) (1412054794146159096460641) := rfl
  have hBridge3 : q11EdgeS000G034082P00LogY = N3.frac (88787490353) (1188299118129) := rfl
  have hInt4 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88787490353 : Int) * (88787490353 : Int) * (1412054794146159096460641 : Int) = (7883218443184068064609 : Int) * 1188299118129 * 1188299118129 := rfl
  have hBridge8 : (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) = N3.frac (7883218443184068064609) (1412054794146159096460641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P00LogY ^ 2) = (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) := pow_two q11EdgeS000G034082P00LogY
  have hBridge10 : (q11EdgeS000G034082P00LogY ^ 2) = N3.frac (7883218443184068064609) (1412054794146159096460641) := hBridge9.trans hBridge8
  have hInt11 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1993898741671151741709275594204098960493262130881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7883218443184068064609 : Int) * (7883218443184068064609 : Int) * (1993898741671151741709275594204098960493262130881 : Int) = (62145133022957441772419849819982902998322881 : Int) * 1412054794146159096460641 * 1412054794146159096460641 := rfl
  have hBridge15 : (q11EdgeS000G034082P00LogP1 * (q11EdgeS000G034082P00LogY ^ 2)) = N3.frac (62145133022957441772419849819982902998322881) (1993898741671151741709275594204098960493262130881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1993898741671151741709275594204098960493262130881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1993898741671151741709275594204098960493262130881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62145133022957441772419849819982902998322881 : Int) * 1993898741671151741709275594204098960493262130881 = (62145133022957441772419849819982902998322881 : Int) * 1993898741671151741709275594204098960493262130881 := rfl
  have hBridge19 : (q11EdgeS000G034082P00LogP1 * (q11EdgeS000G034082P00LogY ^ 2)) = q11EdgeS000G034082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P00LogY ^ 2) 1 q11EdgeS000G034082P00LogP1 q11EdgeS000G034082P00LogP2 q11EdgeS000G034082P00LogP1_exact hBridge19
theorem q11EdgeS000G034082P00LogP3_exact : (q11EdgeS000G034082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P00LogP3 := by
  have hBridge1 : q11EdgeS000G034082P00LogP3 = N3.frac (489903658800705381744843398712602583251997623576464958878551018529) (2815494277218743826898696935172290776731363759159176749915177404807154721) := rfl
  have hBridge2 : q11EdgeS000G034082P00LogP2 = N3.frac (62145133022957441772419849819982902998322881) (1993898741671151741709275594204098960493262130881) := rfl
  have hBridge3 : q11EdgeS000G034082P00LogY = N3.frac (88787490353) (1188299118129) := rfl
  have hInt4 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88787490353 : Int) * (88787490353 : Int) * (1412054794146159096460641 : Int) = (7883218443184068064609 : Int) * 1188299118129 * 1188299118129 := rfl
  have hBridge8 : (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) = N3.frac (7883218443184068064609) (1412054794146159096460641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P00LogY ^ 2) = (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) := pow_two q11EdgeS000G034082P00LogY
  have hBridge10 : (q11EdgeS000G034082P00LogY ^ 2) = N3.frac (7883218443184068064609) (1412054794146159096460641) := hBridge9.trans hBridge8
  have hInt11 : (1993898741671151741709275594204098960493262130881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2815494277218743826898696935172290776731363759159176749915177404807154721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62145133022957441772419849819982902998322881 : Int) * (7883218443184068064609 : Int) * (2815494277218743826898696935172290776731363759159176749915177404807154721 : Int) = (489903658800705381744843398712602583251997623576464958878551018529 : Int) * 1993898741671151741709275594204098960493262130881 * 1412054794146159096460641 := rfl
  have hBridge15 : (q11EdgeS000G034082P00LogP2 * (q11EdgeS000G034082P00LogY ^ 2)) = N3.frac (489903658800705381744843398712602583251997623576464958878551018529) (2815494277218743826898696935172290776731363759159176749915177404807154721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2815494277218743826898696935172290776731363759159176749915177404807154721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2815494277218743826898696935172290776731363759159176749915177404807154721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (489903658800705381744843398712602583251997623576464958878551018529 : Int) * 2815494277218743826898696935172290776731363759159176749915177404807154721 = (489903658800705381744843398712602583251997623576464958878551018529 : Int) * 2815494277218743826898696935172290776731363759159176749915177404807154721 := rfl
  have hBridge19 : (q11EdgeS000G034082P00LogP2 * (q11EdgeS000G034082P00LogY ^ 2)) = q11EdgeS000G034082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P00LogY ^ 2) 2 q11EdgeS000G034082P00LogP2 q11EdgeS000G034082P00LogP3 q11EdgeS000G034082P00LogP2_exact hBridge19
theorem q11EdgeS000G034082P00LogP4_exact : (q11EdgeS000G034082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P00LogP4 := by
  have hBridge1 : q11EdgeS000G034082P00LogP4 = N3.frac (3862017558441075545100618730539774984688409062486729184479417200086929187409898728140161) (3975632192037802307078608251010553810034701125369470096381244475073084212711699497281264773836161) := rfl
  have hBridge2 : q11EdgeS000G034082P00LogP3 = N3.frac (489903658800705381744843398712602583251997623576464958878551018529) (2815494277218743826898696935172290776731363759159176749915177404807154721) := rfl
  have hBridge3 : q11EdgeS000G034082P00LogY = N3.frac (88787490353) (1188299118129) := rfl
  have hInt4 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88787490353 : Int) * (88787490353 : Int) * (1412054794146159096460641 : Int) = (7883218443184068064609 : Int) * 1188299118129 * 1188299118129 := rfl
  have hBridge8 : (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) = N3.frac (7883218443184068064609) (1412054794146159096460641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P00LogY ^ 2) = (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) := pow_two q11EdgeS000G034082P00LogY
  have hBridge10 : (q11EdgeS000G034082P00LogY ^ 2) = N3.frac (7883218443184068064609) (1412054794146159096460641) := hBridge9.trans hBridge8
  have hInt11 : (2815494277218743826898696935172290776731363759159176749915177404807154721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3975632192037802307078608251010553810034701125369470096381244475073084212711699497281264773836161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (489903658800705381744843398712602583251997623576464958878551018529 : Int) * (7883218443184068064609 : Int) * (3975632192037802307078608251010553810034701125369470096381244475073084212711699497281264773836161 : Int) = (3862017558441075545100618730539774984688409062486729184479417200086929187409898728140161 : Int) * 2815494277218743826898696935172290776731363759159176749915177404807154721 * 1412054794146159096460641 := rfl
  have hBridge15 : (q11EdgeS000G034082P00LogP3 * (q11EdgeS000G034082P00LogY ^ 2)) = N3.frac (3862017558441075545100618730539774984688409062486729184479417200086929187409898728140161) (3975632192037802307078608251010553810034701125369470096381244475073084212711699497281264773836161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3975632192037802307078608251010553810034701125369470096381244475073084212711699497281264773836161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3975632192037802307078608251010553810034701125369470096381244475073084212711699497281264773836161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3862017558441075545100618730539774984688409062486729184479417200086929187409898728140161 : Int) * 3975632192037802307078608251010553810034701125369470096381244475073084212711699497281264773836161 = (3862017558441075545100618730539774984688409062486729184479417200086929187409898728140161 : Int) * 3975632192037802307078608251010553810034701125369470096381244475073084212711699497281264773836161 := rfl
  have hBridge19 : (q11EdgeS000G034082P00LogP3 * (q11EdgeS000G034082P00LogY ^ 2)) = q11EdgeS000G034082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P00LogY ^ 2) 3 q11EdgeS000G034082P00LogP3 q11EdgeS000G034082P00LogP4 q11EdgeS000G034082P00LogP3_exact hBridge19
theorem q11EdgeS000G034082P00LogP5_exact : (q11EdgeS000G034082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P00LogP5 := by
  have hBridge1 : q11EdgeS000G034082P00LogP5 = N3.frac (30445128044603391163361700194057432086264579793049671014881719411350544618640983816521333392646773081355662049) (5613810496528782185982691687289216927495305845122935433557157489090395701424100373727354182252690995813510830555119039201) := rfl
  have hBridge2 : q11EdgeS000G034082P00LogP4 = N3.frac (3862017558441075545100618730539774984688409062486729184479417200086929187409898728140161) (3975632192037802307078608251010553810034701125369470096381244475073084212711699497281264773836161) := rfl
  have hBridge3 : q11EdgeS000G034082P00LogY = N3.frac (88787490353) (1188299118129) := rfl
  have hInt4 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88787490353 : Int) * (88787490353 : Int) * (1412054794146159096460641 : Int) = (7883218443184068064609 : Int) * 1188299118129 * 1188299118129 := rfl
  have hBridge8 : (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) = N3.frac (7883218443184068064609) (1412054794146159096460641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P00LogY ^ 2) = (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) := pow_two q11EdgeS000G034082P00LogY
  have hBridge10 : (q11EdgeS000G034082P00LogY ^ 2) = N3.frac (7883218443184068064609) (1412054794146159096460641) := hBridge9.trans hBridge8
  have hInt11 : (3975632192037802307078608251010553810034701125369470096381244475073084212711699497281264773836161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5613810496528782185982691687289216927495305845122935433557157489090395701424100373727354182252690995813510830555119039201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3862017558441075545100618730539774984688409062486729184479417200086929187409898728140161 : Int) * (7883218443184068064609 : Int) * (5613810496528782185982691687289216927495305845122935433557157489090395701424100373727354182252690995813510830555119039201 : Int) = (30445128044603391163361700194057432086264579793049671014881719411350544618640983816521333392646773081355662049 : Int) * 3975632192037802307078608251010553810034701125369470096381244475073084212711699497281264773836161 * 1412054794146159096460641 := rfl
  have hBridge15 : (q11EdgeS000G034082P00LogP4 * (q11EdgeS000G034082P00LogY ^ 2)) = N3.frac (30445128044603391163361700194057432086264579793049671014881719411350544618640983816521333392646773081355662049) (5613810496528782185982691687289216927495305845122935433557157489090395701424100373727354182252690995813510830555119039201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5613810496528782185982691687289216927495305845122935433557157489090395701424100373727354182252690995813510830555119039201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5613810496528782185982691687289216927495305845122935433557157489090395701424100373727354182252690995813510830555119039201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30445128044603391163361700194057432086264579793049671014881719411350544618640983816521333392646773081355662049 : Int) * 5613810496528782185982691687289216927495305845122935433557157489090395701424100373727354182252690995813510830555119039201 = (30445128044603391163361700194057432086264579793049671014881719411350544618640983816521333392646773081355662049 : Int) * 5613810496528782185982691687289216927495305845122935433557157489090395701424100373727354182252690995813510830555119039201 := rfl
  have hBridge19 : (q11EdgeS000G034082P00LogP4 * (q11EdgeS000G034082P00LogY ^ 2)) = q11EdgeS000G034082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P00LogY ^ 2) 4 q11EdgeS000G034082P00LogP4 q11EdgeS000G034082P00LogP5 q11EdgeS000G034082P00LogP4_exact hBridge19
theorem q11EdgeS000G034082P00LogP6_exact : (q11EdgeS000G034082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P00LogP6 := by
  have hBridge1 : q11EdgeS000G034082P00LogP6 = N3.frac (240005594906317955635299515688068388728616753649325468094413400620623159804866486712876849378779574335923429900206305722343301323841) (7927008025051496714572568621276336470569856749297266119571902137121452253537178240793423511522813298043116615638781881127122799033747311632587841) := rfl
  have hBridge2 : q11EdgeS000G034082P00LogP5 = N3.frac (30445128044603391163361700194057432086264579793049671014881719411350544618640983816521333392646773081355662049) (5613810496528782185982691687289216927495305845122935433557157489090395701424100373727354182252690995813510830555119039201) := rfl
  have hBridge3 : q11EdgeS000G034082P00LogY = N3.frac (88787490353) (1188299118129) := rfl
  have hInt4 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88787490353 : Int) * (88787490353 : Int) * (1412054794146159096460641 : Int) = (7883218443184068064609 : Int) * 1188299118129 * 1188299118129 := rfl
  have hBridge8 : (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) = N3.frac (7883218443184068064609) (1412054794146159096460641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P00LogY ^ 2) = (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) := pow_two q11EdgeS000G034082P00LogY
  have hBridge10 : (q11EdgeS000G034082P00LogY ^ 2) = N3.frac (7883218443184068064609) (1412054794146159096460641) := hBridge9.trans hBridge8
  have hInt11 : (5613810496528782185982691687289216927495305845122935433557157489090395701424100373727354182252690995813510830555119039201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7927008025051496714572568621276336470569856749297266119571902137121452253537178240793423511522813298043116615638781881127122799033747311632587841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30445128044603391163361700194057432086264579793049671014881719411350544618640983816521333392646773081355662049 : Int) * (7883218443184068064609 : Int) * (7927008025051496714572568621276336470569856749297266119571902137121452253537178240793423511522813298043116615638781881127122799033747311632587841 : Int) = (240005594906317955635299515688068388728616753649325468094413400620623159804866486712876849378779574335923429900206305722343301323841 : Int) * 5613810496528782185982691687289216927495305845122935433557157489090395701424100373727354182252690995813510830555119039201 * 1412054794146159096460641 := rfl
  have hBridge15 : (q11EdgeS000G034082P00LogP5 * (q11EdgeS000G034082P00LogY ^ 2)) = N3.frac (240005594906317955635299515688068388728616753649325468094413400620623159804866486712876849378779574335923429900206305722343301323841) (7927008025051496714572568621276336470569856749297266119571902137121452253537178240793423511522813298043116615638781881127122799033747311632587841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7927008025051496714572568621276336470569856749297266119571902137121452253537178240793423511522813298043116615638781881127122799033747311632587841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7927008025051496714572568621276336470569856749297266119571902137121452253537178240793423511522813298043116615638781881127122799033747311632587841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (240005594906317955635299515688068388728616753649325468094413400620623159804866486712876849378779574335923429900206305722343301323841 : Int) * 7927008025051496714572568621276336470569856749297266119571902137121452253537178240793423511522813298043116615638781881127122799033747311632587841 = (240005594906317955635299515688068388728616753649325468094413400620623159804866486712876849378779574335923429900206305722343301323841 : Int) * 7927008025051496714572568621276336470569856749297266119571902137121452253537178240793423511522813298043116615638781881127122799033747311632587841 := rfl
  have hBridge19 : (q11EdgeS000G034082P00LogP5 * (q11EdgeS000G034082P00LogY ^ 2)) = q11EdgeS000G034082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P00LogY ^ 2) 5 q11EdgeS000G034082P00LogP5 q11EdgeS000G034082P00LogP6 q11EdgeS000G034082P00LogP5_exact hBridge19
def q11EdgeS000G034082P00LogPositive : QI := ⟨((1688860471909 : Rat) / 1099511627776), ((1688860471911 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G034082P00LogPositive_exact : logPos q11EdgeS000G034082P00LogArgument q11EdgeS000G034082P00LogK = q11EdgeS000G034082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G034082P00LogArgument q11EdgeS000G034082P00LogK q11EdgeS000G034082P00LogDown q11EdgeS000G034082P00LogUp q11EdgeS000G034082P00LogY q11EdgeS000G034082P00LogH0 q11EdgeS000G034082P00LogP6 q11EdgeS000G034082P00LogPositive
    q11EdgeS000G034082P00LogDown_exact q11EdgeS000G034082P00LogUp_exact q11EdgeS000G034082P00LogY_exact q11EdgeS000G034082P00LogH0_exact q11EdgeS000G034082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P00LogDown = N3.frac (638543304241) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G034082P00LogUp = N3.frac (1277086608483) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082P00LogY = N3.frac (88787490353) (1188299118129) := rfl
  have hBridge7 : q11EdgeS000G034082P00LogH0 = N3.frac (240594737126736461529559423359611858638465440516034423056286196164782574372831028769390296913239531179921952599107068281388) (240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265) := rfl
  have hBridge8 : q11EdgeS000G034082P00LogP6 = N3.frac (240005594906317955635299515688068388728616753649325468094413400620623159804866486712876849378779574335923429900206305722343301323841) (7927008025051496714572568621276336470569856749297266119571902137121452253537178240793423511522813298043116615638781881127122799033747311632587841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (638543304241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638543304240 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G034082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1188299118129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188299118128 rfl
  have hInt15 : (0 : Int) * 1188299118129 ≤ (88787490353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88787490353 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G034082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (285365681556873673622086621994048674744750620487832049338421551039311420321208409162005200416699485710055388232603860688503215677594185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88787490353 : Int) * (240594737126736461529559423359611858638465440516034423056286196164782574372831028769390296913239531179921952599107068281388 : Int) * (285365681556873673622086621994048674744750620487832049338421551039311420321208409162005200416699485710055388232603860688503215677594185 : Int) = (21361802901622684516429112925881780748687150014541301678925931417987698420470239992161306448876060552615563073686142101447849339449964 : Int) * 1188299118129 * 240146337907064571289259588845149835231743638930258904657722848144422482783142071542781262240809559265355741084857870010265 := rfl
  have hBridge21 : (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogH0) = N3.frac (21361802901622684516429112925881780748687150014541301678925931417987698420470239992161306448876060552615563073686142101447849339449964) (285365681556873673622086621994048674744750620487832049338421551039311420321208409162005200416699485710055388232603860688503215677594185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (285365681556873673622086621994048674744750620487832049338421551039311420321208409162005200416699485710055388232603860688503215677594185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (285365681556873673622086621994048674744750620487832049338421551039311420321208409162005200416699485710055388232603860688503215677594185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (21361802901622684516429112925881780748687150014541301678925931417987698420470239992161306448876060552615563073686142101447849339449964 : Int) * (285365681556873673622086621994048674744750620487832049338421551039311420321208409162005200416699485710055388232603860688503215677594185 : Int) = (42723605803245369032858225851763561497374300029082603357851862835975396840940479984322612897752121105231126147372284202895698678899928 : Int) * 1 * 285365681556873673622086621994048674744750620487832049338421551039311420321208409162005200416699485710055388232603860688503215677594185 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogH0)) = N3.frac (42723605803245369032858225851763561497374300029082603357851862835975396840940479984322612897752121105231126147372284202895698678899928) (285365681556873673622086621994048674744750620487832049338421551039311420321208409162005200416699485710055388232603860688503215677594185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7927008025051496714572568621276336470569856749297266119571902137121452253537178240793423511522813298043116615638781881127122799033747311632587841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9419656645570199485738124115837008014394041137279799970357921176548512147446008624449912772005373511929749515782271559355143730634892023723228674718428069489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88787490353 : Int) * (240005594906317955635299515688068388728616753649325468094413400620623159804866486712876849378779574335923429900206305722343301323841 : Int) * (9419656645570199485738124115837008014394041137279799970357921176548512147446008624449912772005373511929749515782271559355143730634892023723228674718428069489 : Int) = (21309494442410731424719837735419944221446313949673662543389939100797503014022960551472555945095425499264247913611239122032324562844704916405873 : Int) * 1188299118129 * 7927008025051496714572568621276336470569856749297266119571902137121452253537178240793423511522813298043116615638781881127122799033747311632587841 := rfl
  have hBridge31 : (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogP6) = N3.frac (21309494442410731424719837735419944221446313949673662543389939100797503014022960551472555945095425499264247913611239122032324562844704916405873) (9419656645570199485738124115837008014394041137279799970357921176548512147446008624449912772005373511929749515782271559355143730634892023723228674718428069489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1188299118129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88787490353 : Int) * (88787490353 : Int) * (1412054794146159096460641 : Int) = (7883218443184068064609 : Int) * 1188299118129 * 1188299118129 := rfl
  have hBridge36 : (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) = N3.frac (7883218443184068064609) (1412054794146159096460641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G034082P00LogY ^ 2) = (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogY) := pow_two q11EdgeS000G034082P00LogY
  have hBridge38 : (q11EdgeS000G034082P00LogY ^ 2) = N3.frac (7883218443184068064609) (1412054794146159096460641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1412054794146159096460641 - (7883218443184068064609 : Int) * 1) * (1412054794146159096460641 : Int) = (1404171575702975028396032 : Int) * 1 * 1412054794146159096460641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G034082P00LogY ^ 2)) = N3.frac (1404171575702975028396032) (1412054794146159096460641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9419656645570199485738124115837008014394041137279799970357921176548512147446008624449912772005373511929749515782271559355143730634892023723228674718428069489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1412054794146159096460641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9367068593530956774428360011100897940847633101729992153033141694845240512266436900483927089298888304746768301248440309268356695302955963474668636774468681728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1404171575702975028396032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (21309494442410731424719837735419944221446313949673662543389939100797503014022960551472555945095425499264247913611239122032324562844704916405873 : Int) * 1412054794146159096460641 * (9367068593530956774428360011100897940847633101729992153033141694845240512266436900483927089298888304746768301248440309268356695302955963474668636774468681728 : Int) = (21309494442410731424719837735419944221446313949673662543389939100797503014022960551472555945095425499264247913611239122032324562844704916405873 : Int) * 9419656645570199485738124115837008014394041137279799970357921176548512147446008624449912772005373511929749515782271559355143730634892023723228674718428069489 * (1404171575702975028396032 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogP6) / ((1 : Rat) - (q11EdgeS000G034082P00LogY ^ 2))) = N3.frac (21309494442410731424719837735419944221446313949673662543389939100797503014022960551472555945095425499264247913611239122032324562844704916405873) (9367068593530956774428360011100897940847633101729992153033141694845240512266436900483927089298888304746768301248440309268356695302955963474668636774468681728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9367068593530956774428360011100897940847633101729992153033141694845240512266436900483927089298888304746768301248440309268356695302955963474668636774468681728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4683534296765478387214180005550448970423816550864996076516570847422620256133218450241963544649444152373384150624220154634178347651477981737334318387234340864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (21309494442410731424719837735419944221446313949673662543389939100797503014022960551472555945095425499264247913611239122032324562844704916405873 : Int) * (4683534296765478387214180005550448970423816550864996076516570847422620256133218450241963544649444152373384150624220154634178347651477981737334318387234340864 : Int) = (21309494442410731424719837735419944221446313949673662543389939100797503014022960551472555945095425499264247913611239122032324562844704916405873 : Int) * 1 * 9367068593530956774428360011100897940847633101729992153033141694845240512266436900483927089298888304746768301248440309268356695302955963474668636774468681728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogP6) / ((1 : Rat) - (q11EdgeS000G034082P00LogY ^ 2)))) = N3.frac (21309494442410731424719837735419944221446313949673662543389939100797503014022960551472555945095425499264247913611239122032324562844704916405873) (4683534296765478387214180005550448970423816550864996076516570847422620256133218450241963544649444152373384150624220154634178347651477981737334318387234340864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G034082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G034082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G034082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G034082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1277086608483 : Int) * 549755813888 - (638543304241 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G034082P00LogUp - q11EdgeS000G034082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277086608482 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (638543304241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1277086608482 : Int) = (1 : Int) * 1099511627776 * (638543304241 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G034082P00LogUp - q11EdgeS000G034082P00LogDown) / q11EdgeS000G034082P00LogDown) = N3.frac (1) (1277086608482) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (285365681556873673622086621994048674744750620487832049338421551039311420321208409162005200416699485710055388232603860688503215677594185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4683534296765478387214180005550448970423816550864996076516570847422620256133218450241963544649444152373384150624220154634178347651477981737334318387234340864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((42723605803245369032858225851763561497374300029082603357851862835975396840940479984322612897752121105231126147372284202895698678899928 : Int) * 4683534296765478387214180005550448970423816550864996076516570847422620256133218450241963544649444152373384150624220154634178347651477981737334318387234340864 - (21309494442410731424719837735419944221446313949673662543389939100797503014022960551472555945095425499264247913611239122032324562844704916405873 : Int) * 285365681556873673622086621994048674744750620487832049338421551039311420321208409162005200416699485710055388232603860688503215677594185) * (1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640 : Int) = (269960727962042976615328908506262201923146545655941548242145472632884743183665963384156907346179135793532930156983328596531343498559666435144936342507545024527 : Int) * 285365681556873673622086621994048674744750620487832049338421551039311420321208409162005200416699485710055388232603860688503215677594185 * 4683534296765478387214180005550448970423816550864996076516570847422620256133218450241963544649444152373384150624220154634178347651477981737334318387234340864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogP6) / ((1 : Rat) - (q11EdgeS000G034082P00LogY ^ 2))))) = N3.frac (269960727962042976615328908506262201923146545655941548242145472632884743183665963384156907346179135793532930156983328596531343498559666435144936342507545024527) (1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G034082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (171962805200072210223909311498348508225743233879377697893035867334147338734749708494487377614024734369635858344109035447517267593938734337699290521534464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((269960727962042976615328908506262201923146545655941548242145472632884743183665963384156907346179135793532930156983328596531343498559666435144936342507545024527 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640) * (171962805200072210223909311498348508225743233879377697893035867334147338734749708494487377614024734369635858344109035447517267593938734337699290521534464000000000000000000000 : Int) = (264136528440791804500160051489254982445979803183817663610517724763190393986752018625068130450990972565971734677497225506051768916368072049469172252591675098311889503693104351 : Int) * 1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogP6) / ((1 : Rat) - (q11EdgeS000G034082P00LogY ^ 2))))) + ((q11EdgeS000G034082P00LogK : Rat) * L2.lo)) = N3.frac (264136528440791804500160051489254982445979803183817663610517724763190393986752018625068130450990972565971734677497225506051768916368072049469172252591675098311889503693104351) (171962805200072210223909311498348508225743233879377697893035867334147338734749708494487377614024734369635858344109035447517267593938734337699290521534464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (285365681556873673622086621994048674744750620487832049338421551039311420321208409162005200416699485710055388232603860688503215677594185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4683534296765478387214180005550448970423816550864996076516570847422620256133218450241963544649444152373384150624220154634178347651477981737334318387234340864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((42723605803245369032858225851763561497374300029082603357851862835975396840940479984322612897752121105231126147372284202895698678899928 : Int) * 4683534296765478387214180005550448970423816550864996076516570847422620256133218450241963544649444152373384150624220154634178347651477981737334318387234340864 + (21309494442410731424719837735419944221446313949673662543389939100797503014022960551472555945095425499264247913611239122032324562844704916405873 : Int) * 285365681556873673622086621994048674744750620487832049338421551039311420321208409162005200416699485710055388232603860688503215677594185) * (1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640 : Int) = (269960727962059384926049564769459236198202819012992061903886721353043153436773577461477705025803769661610653634617762067424824152683631325058326765293177546737 : Int) * 285365681556873673622086621994048674744750620487832049338421551039311420321208409162005200416699485710055388232603860688503215677594185 * 4683534296765478387214180005550448970423816550864996076516570847422620256133218450241963544649444152373384150624220154634178347651477981737334318387234340864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogP6) / ((1 : Rat) - (q11EdgeS000G034082P00LogY ^ 2))))) = N3.frac (269960727962059384926049564769459236198202819012992061903886721353043153436773577461477705025803769661610653634617762067424824152683631325058326765293177546737) (1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277086608482 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((269960727962059384926049564769459236198202819012992061903886721353043153436773577461477705025803769661610653634617762067424824152683631325058326765293177546737 : Int) * 1277086608482 + (1 : Int) * 1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640) * (1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640 : Int) = (269960727963471317908729591026085432568467392489081355416083651396005407642441281300933717748102520626621194277236944797315198732296322805472395698517236918257 : Int) * 1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640 * 1277086608482 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogP6) / ((1 : Rat) - (q11EdgeS000G034082P00LogY ^ 2))))) + ((q11EdgeS000G034082P00LogUp - q11EdgeS000G034082P00LogDown) / q11EdgeS000G034082P00LogDown)) = N3.frac (269960727963471317908729591026085432568467392489081355416083651396005407642441281300933717748102520626621194277236944797315198732296322805472395698517236918257) (1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G034082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (171962805200072210223909311498348508225743233879377697893035867334147338734749708494487377614024734369635858344109035447517267593938734337699290521534464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((269960727963471317908729591026085432568467392489081355416083651396005407642441281300933717748102520626621194277236944797315198732296322805472395698517236918257 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640) * (171962805200072210223909311498348508225743233879377697893035867334147338734749708494487377614024734369635858344109035447517267593938734337699290521534464000000000000000000000 : Int) = (264136528440928021741161848586302087186454100272194057203463254463210870465108673504570639377301126817048869386820506622357249971600816828044666702560139943937552061786954529 : Int) * 1803160704254709179077459302136922853613169372083023489458879776257708798611289103343155964690035998663752897990324759534158663845819022968873712579085221232640 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogP6) / ((1 : Rat) - (q11EdgeS000G034082P00LogY ^ 2))))) + ((q11EdgeS000G034082P00LogUp - q11EdgeS000G034082P00LogDown) / q11EdgeS000G034082P00LogDown)) + ((q11EdgeS000G034082P00LogK : Rat) * L2.hi)) = N3.frac (264136528440928021741161848586302087186454100272194057203463254463210870465108673504570639377301126817048869386820506622357249971600816828044666702560139943937552061786954529) (171962805200072210223909311498348508225743233879377697893035867334147338734749708494487377614024734369635858344109035447517267593938734337699290521534464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (171962805200072210223909311498348508225743233879377697893035867334147338734749708494487377614024734369635858344109035447517267593938734337699290521534464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1688860471909 : Int) * 171962805200072210223909311498348508225743233879377697893035867334147338734749708494487377614024734369635858344109035447517267593938734337699290521534464000000000000000000000 ≤ (264136528440791804500160051489254982445979803183817663610517724763190393986752018625068130450990972565971734677497225506051768916368072049469172252591675098311889503693104351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47324084663205893558577246422673114069891011498954917864221933674606512702391068804501893991354178941099897837904229034454647465691620645219724164058681939853928514638053376 rfl
  have hInt114 : (264136528440791804500160051489254982445979803183817663610517724763190393986752018625068130450990972565971734677497225506051768916368072049469172252591675098311889503693104351 : Int) * 1099511627776 < ((1688860471909 : Int)+1) * 171962805200072210223909311498348508225743233879377697893035867334147338734749708494487377614024734369635858344109035447517267593938734337699290521534464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124638720536866316665332065075675394155852222380422780028813933659540826032358639689985483622670555428535960506204806413062620128247113692479566357475782060146071485361946623 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogP6) / ((1 : Rat) - (q11EdgeS000G034082P00LogY ^ 2))))) + ((q11EdgeS000G034082P00LogK : Rat) * L2.lo))) = N3.frac (1688860471909) 1099511627776 := root129_rdn_cert (1688860471909 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (171962805200072210223909311498348508225743233879377697893035867334147338734749708494487377614024734369635858344109035447517267593938734337699290521534464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1688860471911 : Int)-1) * 171962805200072210223909311498348508225743233879377697893035867334147338734749708494487377614024734369635858344109035447517267593938734337699290521534464000000000000000000000 < (264136528440928021741161848586302087186454100272194057203463254463210870465108673504570639377301126817048869386820506622357249971600816828044666702560139943937552061786954529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25133719848175298450201511071185027774293625971573730943253139589504814011698086953262250416796030153533463096077043896622753899659479496401007924229010348119301502485397503 rfl
  have hInt118 : (264136528440928021741161848586302087186454100272194057203463254463210870465108673504570639377301126817048869386820506622357249971600816828044666702560139943937552061786954529 : Int) * 1099511627776 ≤ (1688860471911 : Int) * 171962805200072210223909311498348508225743233879377697893035867334147338734749708494487377614024734369635858344109035447517267593938734337699290521534464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146829085351896911773707800427163480451449607907803966949782727744642524723051621541225127197228704216102395248031991550894513694279254841298282597305453651880698497514602496 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogP6) / ((1 : Rat) - (q11EdgeS000G034082P00LogY ^ 2))))) + ((q11EdgeS000G034082P00LogUp - q11EdgeS000G034082P00LogDown) / q11EdgeS000G034082P00LogDown)) + ((q11EdgeS000G034082P00LogK : Rat) * L2.hi))) = N3.frac (1688860471911) 1099511627776 := root129_rup_cert (1688860471911 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G034082P00LogPositive.lo = N3.frac (1688860471909) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G034082P00LogPositive.hi = N3.frac (1688860471911) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1688860471909 : Int) * 1099511627776 = (1688860471909 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogP6) / ((1 : Rat) - (q11EdgeS000G034082P00LogY ^ 2))))) + ((q11EdgeS000G034082P00LogK : Rat) * L2.lo))) = q11EdgeS000G034082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1688860471911 : Int) * 1099511627776 = (1688860471911 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082P00LogY * q11EdgeS000G034082P00LogP6) / ((1 : Rat) - (q11EdgeS000G034082P00LogY ^ 2))))) + ((q11EdgeS000G034082P00LogUp - q11EdgeS000G034082P00LogDown) / q11EdgeS000G034082P00LogDown)) + ((q11EdgeS000G034082P00LogK : Rat) * L2.hi))) = q11EdgeS000G034082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G034082P00LogValue : QI := ⟨((1688860471909 : Rat) / 1099511627776), ((1688860471911 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G034082P00LogValue_exact : logI q11EdgeS000G034082P00LogArgument = q11EdgeS000G034082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G034082P00LogArgument q11EdgeS000G034082P00LogK q11EdgeS000G034082P00LogPositive q11EdgeS000G034082P00LogValue q11EdgeS000G034082P00LogK_exact q11EdgeS000G034082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P00LogArgument = N3.frac (7269571174447713321661369832053320545087041) (1564689893027194140345171817223076025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564689893027194140345171817223076025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564689893027194140345171817223076024999999 rfl
  have hInt7 : (0 : Int) * 1564689893027194140345171817223076025000000 < (7269571174447713321661369832053320545087041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7269571174447713321661369832053320545087040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G034082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P00LogPositive.lo = N3.frac (1688860471909) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G034082P00LogPositive.hi = N3.frac (1688860471911) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G034082P00LogValue.lo = N3.frac (1688860471909) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G034082P00LogValue.hi = N3.frac (1688860471911) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1688860471909 : Int) * 1099511627776 = (1688860471909 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G034082P00LogPositive.lo = q11EdgeS000G034082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1688860471911 : Int) * 1099511627776 = (1688860471911 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G034082P00LogPositive.hi = q11EdgeS000G034082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G034082P00AtanMagnitude : Rat := ((2695149564667757071071 : Rat) / 75762777925000000000)
def q11EdgeS000G034082P00AtanReduced : Rat := ((75762777925000000000 : Rat) / 2695149564667757071071)
def q11EdgeS000G034082P00AtanRatio : Rat := ((75762777925000000000 : Rat) / 2695149564667757071071)
def q11EdgeS000G034082P00AtanDown : Rat := ((1931758639 : Rat) / 68719476736)
def q11EdgeS000G034082P00AtanUp : Rat := ((30908138225 : Rat) / 1099511627776)
def q11EdgeS000G034082P00AtanIndex : Nat := 0
theorem q11EdgeS000G034082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G034082P00AtanArgument = q11EdgeS000G034082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G034082P00AtanArgument = N3.frac (2695149564667757071071) (75762777925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (0 : Int) * 75762777925000000000 ≤ (2695149564667757071071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695149564667757071071 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G034082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G034082P00AtanMagnitude = N3.frac (2695149564667757071071) (75762777925000000000) := rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695149564667757071071 : Int) * 75762777925000000000 = (2695149564667757071071 : Int) * 75762777925000000000 := rfl
  have hBridge11 : q11EdgeS000G034082P00AtanArgument = q11EdgeS000G034082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G034082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G034082P00AtanMagnitude = q11EdgeS000G034082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G034082P00AtanMagnitude = N3.frac (2695149564667757071071) (75762777925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (1 : Int) * 75762777925000000000 < (2695149564667757071071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2619386786742757071070 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G034082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2695149564667757071071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695149564667757071071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 75762777925000000000 * (2695149564667757071071 : Int) = (75762777925000000000 : Int) * 1 * (2695149564667757071071 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G034082P00AtanMagnitude) = N3.frac (75762777925000000000) (2695149564667757071071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G034082P00AtanReduced = N3.frac (75762777925000000000) (2695149564667757071071) := rfl
  have hInt14 : (2695149564667757071071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2695149564667757071071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (75762777925000000000 : Int) * 2695149564667757071071 = (75762777925000000000 : Int) * 2695149564667757071071 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G034082P00AtanMagnitude) = q11EdgeS000G034082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G034082P00AtanIndex_exact : atIdx q11EdgeS000G034082P00AtanReduced = q11EdgeS000G034082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G034082P00AtanReduced = N3.frac (75762777925000000000) (2695149564667757071071) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2695149564667757071071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2695149564667757071070 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (75762777925000000000 : Int) * 8 < (1 : Int) * 2695149564667757071071 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2089047341267757071070 rfl
  have hBridge13 : q11EdgeS000G034082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G034082P00AtanIndex]
theorem q11EdgeS000G034082P00AtanRatio_exact : (q11EdgeS000G034082P00AtanReduced - (q11EdgeS000G034082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G034082P00AtanReduced * ((q11EdgeS000G034082P00AtanIndex : Rat) / 4)) = q11EdgeS000G034082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G034082P00AtanReduced = N3.frac (75762777925000000000) (2695149564667757071071) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G034082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G034082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G034082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G034082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2695149564667757071071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2695149564667757071071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((75762777925000000000 : Int) * 1 - (0 : Int) * 2695149564667757071071) * (2695149564667757071071 : Int) = (75762777925000000000 : Int) * 2695149564667757071071 * 1 := rfl
  have hBridge16 : (q11EdgeS000G034082P00AtanReduced - ((q11EdgeS000G034082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (75762777925000000000) (2695149564667757071071) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2695149564667757071071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75762777925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2695149564667757071071 * 1 := rfl
  have hBridge22 : (q11EdgeS000G034082P00AtanReduced * ((q11EdgeS000G034082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G034082P00AtanReduced * ((q11EdgeS000G034082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2695149564667757071071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2695149564667757071071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (75762777925000000000 : Int) * 1 * (2695149564667757071071 : Int) = (75762777925000000000 : Int) * 2695149564667757071071 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P00AtanReduced - ((q11EdgeS000G034082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P00AtanReduced * ((q11EdgeS000G034082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (75762777925000000000) (2695149564667757071071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G034082P00AtanRatio = N3.frac (75762777925000000000) (2695149564667757071071) := rfl
  have hInt35 : (2695149564667757071071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2695149564667757071071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (75762777925000000000 : Int) * 2695149564667757071071 = (75762777925000000000 : Int) * 2695149564667757071071 := rfl
  have hBridge38 : ((q11EdgeS000G034082P00AtanReduced - ((q11EdgeS000G034082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P00AtanReduced * ((q11EdgeS000G034082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G034082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G034082P00AtanDown_exact : rdn q11EdgeS000G034082P00AtanRatio = q11EdgeS000G034082P00AtanDown := by
  have hBridge1 : q11EdgeS000G034082P00AtanRatio = N3.frac (75762777925000000000) (2695149564667757071071) := rfl
  have hInt2 : 0 < (2695149564667757071071 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30908138224 : Int) * 2695149564667757071071 ≤ (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2043887456084140282096 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 < ((30908138224 : Int)+1) * 2695149564667757071071 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 651262108583616788974 rfl
  have hBridge5 : (rdn q11EdgeS000G034082P00AtanRatio) = N3.frac (30908138224) 1099511627776 := root129_rdn_cert (30908138224 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P00AtanDown = N3.frac (1931758639) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30908138224 : Int) * 68719476736 = (1931758639 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G034082P00AtanRatio) = q11EdgeS000G034082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G034082P00AtanUp_exact : rup q11EdgeS000G034082P00AtanRatio = q11EdgeS000G034082P00AtanUp := by
  have hBridge1 : q11EdgeS000G034082P00AtanRatio = N3.frac (75762777925000000000) (2695149564667757071071) := rfl
  have hInt2 : 0 < (2695149564667757071071 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30908138225 : Int)-1) * 2695149564667757071071 < (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2043887456084140282095 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 ≤ (30908138225 : Int) * 2695149564667757071071 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 651262108583616788975 rfl
  have hBridge5 : (rup q11EdgeS000G034082P00AtanRatio) = N3.frac (30908138225) 1099511627776 := root129_rup_cert (30908138225 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P00AtanUp = N3.frac (30908138225) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30908138225 : Int) * 1099511627776 = (30908138225 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G034082P00AtanRatio) = q11EdgeS000G034082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G034082P00AtanH0 : Rat := ((8135557550364506598475807689959975188288312611135198861402801153142039454048344517135094303816036721522493169253 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS000G034082P00AtanH1 : Rat := ((574136147547631792067945279512003230428767878219402670101802865131897800367820341869583547 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS000G034082P00AtanH2 : Rat := ((72940249775610652336999720524702551971844799310977155766705814772773 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS000G034082P00AtanH3 : Rat := ((2206417726039879138639202777800102292150356735 : Rat) / (693 * 2 ^ 144))
def q11EdgeS000G034082P00AtanH4 : Rat := ((51912446088611937159767 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G034082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P00AtanP1 : Rat := ((3731691439351132321 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G034082P00AtanP2 : Rat := ((13925520998526525673587093744850847041 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G034082P00AtanP3 : Rat := ((51965747498705867979885522688383080857072241719322312161 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G034082P00AtanP4 : Rat := ((193920135080403204651323565136376192482651377947008158672467963695178455681 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G034082P00AtanP5 : Rat := ((723650107997355842584924626903431144119256757101979871953583494883660203532460362611465165601 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G034082P00AtanP6 : Rat := ((2700438913099255174423807079545558304090466456018640864035655159363399659332871126005725447684234374647128489921 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G034082P00AtanH6_exact : hsum (-q11EdgeS000G034082P00AtanDown ^ 2) 6 0 = q11EdgeS000G034082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G034082P00AtanDown = N3.frac (1931758639) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1931758639 : Int) * (1931758639 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3731691439351132321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P00AtanDown ^ 2) = (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) := pow_two q11EdgeS000G034082P00AtanDown
  have hBridge8 : (q11EdgeS000G034082P00AtanDown ^ 2) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P00AtanDown ^ 2)) = N3.frac (-3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G034082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G034082P00AtanH5_exact : hsum (-q11EdgeS000G034082P00AtanDown ^ 2) 5 1 = q11EdgeS000G034082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G034082P00AtanDown = N3.frac (1931758639) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1931758639 : Int) * (1931758639 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3731691439351132321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P00AtanDown ^ 2) = (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) := pow_two q11EdgeS000G034082P00AtanDown
  have hBridge8 : (q11EdgeS000G034082P00AtanDown ^ 2) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P00AtanDown ^ 2)) = N3.frac (-3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3731691439351132321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH6)) = q11EdgeS000G034082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P00AtanDown ^ 2) 5 0 q11EdgeS000G034082P00AtanH6 q11EdgeS000G034082P00AtanH5 q11EdgeS000G034082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c3db94bc3e53d4d2 : q11EdgeS000G034082P00AtanH4 = N3.frac (51912446088611937159767) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G034082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P00AtanH4_exact : hsum (-q11EdgeS000G034082P00AtanDown ^ 2) 4 2 = q11EdgeS000G034082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G034082P00AtanDown = N3.frac (1931758639) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1931758639 : Int) * (1931758639 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3731691439351132321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P00AtanDown ^ 2) = (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) := pow_two q11EdgeS000G034082P00AtanDown
  have hBridge8 : (q11EdgeS000G034082P00AtanDown ^ 2) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P00AtanDown ^ 2)) = N3.frac (-3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P00AtanH4 = N3.frac (51912446088611937159767) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c3db94bc3e53d4d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3731691439351132321 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-3731691439351132321 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH5) = N3.frac (-3731691439351132321) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-3731691439351132321 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51912446088611937159767 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH5)) = N3.frac (51912446088611937159767) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51912446088611937159767 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51912446088611937159767 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH5)) = q11EdgeS000G034082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P00AtanDown ^ 2) 4 1 q11EdgeS000G034082P00AtanH5 q11EdgeS000G034082P00AtanH4 q11EdgeS000G034082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_55c0f8aa0eba3827 : q11EdgeS000G034082P00AtanH3 = N3.frac (2206417726039879138639202777800102292150356735) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G034082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P00AtanH3_exact : hsum (-q11EdgeS000G034082P00AtanDown ^ 2) 3 3 = q11EdgeS000G034082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G034082P00AtanDown = N3.frac (1931758639) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1931758639 : Int) * (1931758639 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3731691439351132321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P00AtanDown ^ 2) = (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) := pow_two q11EdgeS000G034082P00AtanDown
  have hBridge8 : (q11EdgeS000G034082P00AtanDown ^ 2) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P00AtanDown ^ 2)) = N3.frac (-3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P00AtanH3 = N3.frac (2206417726039879138639202777800102292150356735) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_55c0f8aa0eba3827
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P00AtanH4 = N3.frac (51912446088611937159767) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c3db94bc3e53d4d2
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3731691439351132321 : Int) * (51912446088611937159767 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-193721230664650338976190170297928134529207 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH4) = N3.frac (-193721230664650338976190170297928134529207) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-193721230664650338976190170297928134529207 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2206417726039879138639202777800102292150356735 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH4)) = N3.frac (2206417726039879138639202777800102292150356735) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2206417726039879138639202777800102292150356735 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2206417726039879138639202777800102292150356735 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH4)) = q11EdgeS000G034082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P00AtanDown ^ 2) 3 2 q11EdgeS000G034082P00AtanH4 q11EdgeS000G034082P00AtanH3 q11EdgeS000G034082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_093277146d29df35 : q11EdgeS000G034082P00AtanH2 = N3.frac (72940249775610652336999720524702551971844799310977155766705814772773) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G034082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P00AtanH2_exact : hsum (-q11EdgeS000G034082P00AtanDown ^ 2) 2 4 = q11EdgeS000G034082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G034082P00AtanDown = N3.frac (1931758639) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1931758639 : Int) * (1931758639 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3731691439351132321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P00AtanDown ^ 2) = (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) := pow_two q11EdgeS000G034082P00AtanDown
  have hBridge8 : (q11EdgeS000G034082P00AtanDown ^ 2) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P00AtanDown ^ 2)) = N3.frac (-3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P00AtanH2 = N3.frac (72940249775610652336999720524702551971844799310977155766705814772773) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_093277146d29df35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P00AtanH3 = N3.frac (2206417726039879138639202777800102292150356735) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_55c0f8aa0eba3827
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3731691439351132321 : Int) * (2206417726039879138639202777800102292150356735 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-8233670139895608931494532016211525029900360320675666506338531935 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH3) = N3.frac (-8233670139895608931494532016211525029900360320675666506338531935) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-8233670139895608931494532016211525029900360320675666506338531935 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72940249775610652336999720524702551971844799310977155766705814772773 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH3)) = N3.frac (72940249775610652336999720524702551971844799310977155766705814772773) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72940249775610652336999720524702551971844799310977155766705814772773 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72940249775610652336999720524702551971844799310977155766705814772773 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH3)) = q11EdgeS000G034082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P00AtanDown ^ 2) 2 3 q11EdgeS000G034082P00AtanH3 q11EdgeS000G034082P00AtanH2 q11EdgeS000G034082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_61527048e6f8c4d2 : q11EdgeS000G034082P00AtanH1 = N3.frac (574136147547631792067945279512003230428767878219402670101802865131897800367820341869583547) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G034082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P00AtanH1_exact : hsum (-q11EdgeS000G034082P00AtanDown ^ 2) 1 5 = q11EdgeS000G034082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G034082P00AtanDown = N3.frac (1931758639) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1931758639 : Int) * (1931758639 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3731691439351132321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P00AtanDown ^ 2) = (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) := pow_two q11EdgeS000G034082P00AtanDown
  have hBridge8 : (q11EdgeS000G034082P00AtanDown ^ 2) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P00AtanDown ^ 2)) = N3.frac (-3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P00AtanH1 = N3.frac (574136147547631792067945279512003230428767878219402670101802865131897800367820341869583547) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_61527048e6f8c4d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P00AtanH2 = N3.frac (72940249775610652336999720524702551971844799310977155766705814772773) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_093277146d29df35
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3731691439351132321 : Int) * (72940249775610652336999720524702551971844799310977155766705814772773 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-272190505671779621521217097574839887258975951533943541933028179701418681655706871096133 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH2) = N3.frac (-272190505671779621521217097574839887258975951533943541933028179701418681655706871096133) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-272190505671779621521217097574839887258975951533943541933028179701418681655706871096133 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (574136147547631792067945279512003230428767878219402670101802865131897800367820341869583547 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH2)) = N3.frac (574136147547631792067945279512003230428767878219402670101802865131897800367820341869583547) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (574136147547631792067945279512003230428767878219402670101802865131897800367820341869583547 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (574136147547631792067945279512003230428767878219402670101802865131897800367820341869583547 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH2)) = q11EdgeS000G034082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P00AtanDown ^ 2) 1 4 q11EdgeS000G034082P00AtanH2 q11EdgeS000G034082P00AtanH1 q11EdgeS000G034082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_72f48495d5cc1713 : q11EdgeS000G034082P00AtanH0 = N3.frac (8135557550364506598475807689959975188288312611135198861402801153142039454048344517135094303816036721522493169253) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G034082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P00AtanH0_exact : hsum (-q11EdgeS000G034082P00AtanDown ^ 2) 0 6 = q11EdgeS000G034082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G034082P00AtanDown = N3.frac (1931758639) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1931758639 : Int) * (1931758639 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3731691439351132321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P00AtanDown ^ 2) = (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) := pow_two q11EdgeS000G034082P00AtanDown
  have hBridge8 : (q11EdgeS000G034082P00AtanDown ^ 2) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P00AtanDown ^ 2)) = N3.frac (-3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P00AtanH0 = N3.frac (8135557550364506598475807689959975188288312611135198861402801153142039454048344517135094303816036721522493169253) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_72f48495d5cc1713
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P00AtanH1 = N3.frac (574136147547631792067945279512003230428767878219402670101802865131897800367820341869583547) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_61527048e6f8c4d2
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3731691439351132321 : Int) * (574136147547631792067945279512003230428767878219402670101802865131897800367820341869583547 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-2142498946825536161242577915077611568427420832129490597962063217064817973773739466622725587186834483161522587 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH1) = N3.frac (-2142498946825536161242577915077611568427420832129490597962063217064817973773739466622725587186834483161522587) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-2142498946825536161242577915077611568427420832129490597962063217064817973773739466622725587186834483161522587 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8135557550364506598475807689959975188288312611135198861402801153142039454048344517135094303816036721522493169253 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH1)) = N3.frac (8135557550364506598475807689959975188288312611135198861402801153142039454048344517135094303816036721522493169253) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8135557550364506598475807689959975188288312611135198861402801153142039454048344517135094303816036721522493169253 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8135557550364506598475807689959975188288312611135198861402801153142039454048344517135094303816036721522493169253 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P00AtanDown ^ 2)) * q11EdgeS000G034082P00AtanH1)) = q11EdgeS000G034082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P00AtanDown ^ 2) 0 5 q11EdgeS000G034082P00AtanH1 q11EdgeS000G034082P00AtanH0 q11EdgeS000G034082P00AtanH1_exact hBridge33
theorem q11EdgeS000G034082P00AtanP0_exact : (q11EdgeS000G034082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G034082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c651a1a51cddd80e : q11EdgeS000G034082P00AtanP1 = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G034082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P00AtanP1_exact : (q11EdgeS000G034082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G034082P00AtanP1 = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c651a1a51cddd80e
  have hBridge2 : q11EdgeS000G034082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P00AtanDown = N3.frac (1931758639) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1931758639 : Int) * (1931758639 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3731691439351132321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P00AtanDown ^ 2) = (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) := pow_two q11EdgeS000G034082P00AtanDown
  have hBridge10 : (q11EdgeS000G034082P00AtanDown ^ 2) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3731691439351132321 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3731691439351132321 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P00AtanP0 * (q11EdgeS000G034082P00AtanDown ^ 2)) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3731691439351132321 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (3731691439351132321 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P00AtanP0 * (q11EdgeS000G034082P00AtanDown ^ 2)) = q11EdgeS000G034082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P00AtanDown ^ 2) 0 q11EdgeS000G034082P00AtanP0 q11EdgeS000G034082P00AtanP1 q11EdgeS000G034082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a8ac9062f42a6306 : q11EdgeS000G034082P00AtanP2 = N3.frac (13925520998526525673587093744850847041) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G034082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P00AtanP2_exact : (q11EdgeS000G034082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G034082P00AtanP2 = N3.frac (13925520998526525673587093744850847041) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_a8ac9062f42a6306
  have hBridge2 : q11EdgeS000G034082P00AtanP1 = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c651a1a51cddd80e
  have hBridge3 : q11EdgeS000G034082P00AtanDown = N3.frac (1931758639) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1931758639 : Int) * (1931758639 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3731691439351132321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P00AtanDown ^ 2) = (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) := pow_two q11EdgeS000G034082P00AtanDown
  have hBridge10 : (q11EdgeS000G034082P00AtanDown ^ 2) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3731691439351132321 : Int) * (3731691439351132321 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (13925520998526525673587093744850847041 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P00AtanP1 * (q11EdgeS000G034082P00AtanDown ^ 2)) = N3.frac (13925520998526525673587093744850847041) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13925520998526525673587093744850847041 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (13925520998526525673587093744850847041 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P00AtanP1 * (q11EdgeS000G034082P00AtanDown ^ 2)) = q11EdgeS000G034082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P00AtanDown ^ 2) 1 q11EdgeS000G034082P00AtanP1 q11EdgeS000G034082P00AtanP2 q11EdgeS000G034082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_440e6e09f493c4f4 : q11EdgeS000G034082P00AtanP3 = N3.frac (51965747498705867979885522688383080857072241719322312161) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G034082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P00AtanP3_exact : (q11EdgeS000G034082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G034082P00AtanP3 = N3.frac (51965747498705867979885522688383080857072241719322312161) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_440e6e09f493c4f4
  have hBridge2 : q11EdgeS000G034082P00AtanP2 = N3.frac (13925520998526525673587093744850847041) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_a8ac9062f42a6306
  have hBridge3 : q11EdgeS000G034082P00AtanDown = N3.frac (1931758639) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1931758639 : Int) * (1931758639 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3731691439351132321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P00AtanDown ^ 2) = (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) := pow_two q11EdgeS000G034082P00AtanDown
  have hBridge10 : (q11EdgeS000G034082P00AtanDown ^ 2) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13925520998526525673587093744850847041 : Int) * (3731691439351132321 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (51965747498705867979885522688383080857072241719322312161 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P00AtanP2 * (q11EdgeS000G034082P00AtanDown ^ 2)) = N3.frac (51965747498705867979885522688383080857072241719322312161) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51965747498705867979885522688383080857072241719322312161 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (51965747498705867979885522688383080857072241719322312161 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P00AtanP2 * (q11EdgeS000G034082P00AtanDown ^ 2)) = q11EdgeS000G034082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P00AtanDown ^ 2) 2 q11EdgeS000G034082P00AtanP2 q11EdgeS000G034082P00AtanP3 q11EdgeS000G034082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d2c41ab95b3bc91c : q11EdgeS000G034082P00AtanP4 = N3.frac (193920135080403204651323565136376192482651377947008158672467963695178455681) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G034082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P00AtanP4_exact : (q11EdgeS000G034082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G034082P00AtanP4 = N3.frac (193920135080403204651323565136376192482651377947008158672467963695178455681) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_d2c41ab95b3bc91c
  have hBridge2 : q11EdgeS000G034082P00AtanP3 = N3.frac (51965747498705867979885522688383080857072241719322312161) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_440e6e09f493c4f4
  have hBridge3 : q11EdgeS000G034082P00AtanDown = N3.frac (1931758639) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1931758639 : Int) * (1931758639 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3731691439351132321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P00AtanDown ^ 2) = (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) := pow_two q11EdgeS000G034082P00AtanDown
  have hBridge10 : (q11EdgeS000G034082P00AtanDown ^ 2) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51965747498705867979885522688383080857072241719322312161 : Int) * (3731691439351132321 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (193920135080403204651323565136376192482651377947008158672467963695178455681 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P00AtanP3 * (q11EdgeS000G034082P00AtanDown ^ 2)) = N3.frac (193920135080403204651323565136376192482651377947008158672467963695178455681) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193920135080403204651323565136376192482651377947008158672467963695178455681 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (193920135080403204651323565136376192482651377947008158672467963695178455681 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P00AtanP3 * (q11EdgeS000G034082P00AtanDown ^ 2)) = q11EdgeS000G034082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P00AtanDown ^ 2) 3 q11EdgeS000G034082P00AtanP3 q11EdgeS000G034082P00AtanP4 q11EdgeS000G034082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_95ebdeb5123503dd : q11EdgeS000G034082P00AtanP5 = N3.frac (723650107997355842584924626903431144119256757101979871953583494883660203532460362611465165601) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G034082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P00AtanP5_exact : (q11EdgeS000G034082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G034082P00AtanP5 = N3.frac (723650107997355842584924626903431144119256757101979871953583494883660203532460362611465165601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_95ebdeb5123503dd
  have hBridge2 : q11EdgeS000G034082P00AtanP4 = N3.frac (193920135080403204651323565136376192482651377947008158672467963695178455681) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_d2c41ab95b3bc91c
  have hBridge3 : q11EdgeS000G034082P00AtanDown = N3.frac (1931758639) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1931758639 : Int) * (1931758639 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3731691439351132321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P00AtanDown ^ 2) = (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) := pow_two q11EdgeS000G034082P00AtanDown
  have hBridge10 : (q11EdgeS000G034082P00AtanDown ^ 2) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193920135080403204651323565136376192482651377947008158672467963695178455681 : Int) * (3731691439351132321 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (723650107997355842584924626903431144119256757101979871953583494883660203532460362611465165601 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P00AtanP4 * (q11EdgeS000G034082P00AtanDown ^ 2)) = N3.frac (723650107997355842584924626903431144119256757101979871953583494883660203532460362611465165601) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (723650107997355842584924626903431144119256757101979871953583494883660203532460362611465165601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (723650107997355842584924626903431144119256757101979871953583494883660203532460362611465165601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P00AtanP4 * (q11EdgeS000G034082P00AtanDown ^ 2)) = q11EdgeS000G034082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P00AtanDown ^ 2) 4 q11EdgeS000G034082P00AtanP4 q11EdgeS000G034082P00AtanP5 q11EdgeS000G034082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7a01387fdb7f6121 : q11EdgeS000G034082P00AtanP6 = N3.frac (2700438913099255174423807079545558304090466456018640864035655159363399659332871126005725447684234374647128489921) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G034082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P00AtanP6_exact : (q11EdgeS000G034082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G034082P00AtanP6 = N3.frac (2700438913099255174423807079545558304090466456018640864035655159363399659332871126005725447684234374647128489921) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_7a01387fdb7f6121
  have hBridge2 : q11EdgeS000G034082P00AtanP5 = N3.frac (723650107997355842584924626903431144119256757101979871953583494883660203532460362611465165601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_95ebdeb5123503dd
  have hBridge3 : q11EdgeS000G034082P00AtanDown = N3.frac (1931758639) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1931758639 : Int) * (1931758639 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3731691439351132321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P00AtanDown ^ 2) = (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanDown) := pow_two q11EdgeS000G034082P00AtanDown
  have hBridge10 : (q11EdgeS000G034082P00AtanDown ^ 2) = N3.frac (3731691439351132321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (723650107997355842584924626903431144119256757101979871953583494883660203532460362611465165601 : Int) * (3731691439351132321 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (2700438913099255174423807079545558304090466456018640864035655159363399659332871126005725447684234374647128489921 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P00AtanP5 * (q11EdgeS000G034082P00AtanDown ^ 2)) = N3.frac (2700438913099255174423807079545558304090466456018640864035655159363399659332871126005725447684234374647128489921) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2700438913099255174423807079545558304090466456018640864035655159363399659332871126005725447684234374647128489921 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (2700438913099255174423807079545558304090466456018640864035655159363399659332871126005725447684234374647128489921 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P00AtanP5 * (q11EdgeS000G034082P00AtanDown ^ 2)) = q11EdgeS000G034082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P00AtanDown ^ 2) 5 q11EdgeS000G034082P00AtanP5 q11EdgeS000G034082P00AtanP6 q11EdgeS000G034082P00AtanP5_exact hBridge19
def q11EdgeS000G034082P00AtanSeries : QI := ⟨((964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681 : Rat) / (45045 * 2 ^ 468)), ((964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS000G034082P00AtanShifted : QI := ⟨((964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681 : Rat) / (45045 * 2 ^ 468)), ((964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS000G034082P00AtanPositive : QI := ⟨((1010169231623133295688573196357743181986175583119552817283381100098626542960781376600275292474068170755171892141599564754065284572705516728630052873876946086517 : Rat) / (859165191650390625 * 2 ^ 468)), ((1010169231623728841014819902180817973172955482272255731865110594327123532277984986446162260828967485968656721157461781359532997059245040595955706384801224398219 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS000G034082P00AtanValue : QI := ⟨((424052206367 : Rat) / 274877906944), ((848104412735 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_dacf10bcc3651360 : q11EdgeS000G034082P00AtanSeries.lo = N3.frac (964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G034082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_15651ec460386051 : q11EdgeS000G034082P00AtanSeries.hi = N3.frac (964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G034082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P00AtanSeries_exact : atser q11EdgeS000G034082P00AtanRatio = q11EdgeS000G034082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G034082P00AtanRatio q11EdgeS000G034082P00AtanDown q11EdgeS000G034082P00AtanUp q11EdgeS000G034082P00AtanH0 q11EdgeS000G034082P00AtanP6 q11EdgeS000G034082P00AtanSeries
    q11EdgeS000G034082P00AtanDown_exact q11EdgeS000G034082P00AtanUp_exact q11EdgeS000G034082P00AtanH0_exact q11EdgeS000G034082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P00AtanDown = N3.frac (1931758639) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G034082P00AtanUp = N3.frac (30908138225) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082P00AtanH0 = N3.frac (8135557550364506598475807689959975188288312611135198861402801153142039454048344517135094303816036721522493169253) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_72f48495d5cc1713
  have hBridge7 : q11EdgeS000G034082P00AtanP6 = N3.frac (2700438913099255174423807079545558304090466456018640864035655159363399659332871126005725447684234374647128489921) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_7a01387fdb7f6121
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (1931758639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1931758639 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G034082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1931758639 : Int) * (8135557550364506598475807689959975188288312611135198861402801153142039454048344517135094303816036721522493169253 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (15715933580998313220578145737582815634201599509293067997497824786381296709436733044624001951476319603542313412522971926667 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanH0) = N3.frac (15715933580998313220578145737582815634201599509293067997497824786381296709436733044624001951476319603542313412522971926667) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1931758639 : Int) * (2700438913099255174423807079545558304090466456018640864035655159363399659332871126005725447684234374647128489921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5216596199471256447658641173181492448004947613953723034139301258125169032325930774335217697026162297325353036947916177519 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanP6) = N3.frac (5216596199471256447658641173181492448004947613953723034139301258125169032325930774335217697026162297325353036947916177519) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5216596199471256447658641173181492448004947613953723034139301258125169032325930774335217697026162297325353036947916177519 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (5216596199471256447658641173181492448004947613953723034139301258125169032325930774335217697026162297325353036947916177519 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanP6) / (13 : Rat)) = N3.frac (5216596199471256447658641173181492448004947613953723034139301258125169032325930774335217697026162297325353036947916177519) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((15715933580998313220578145737582815634201599509293067997497824786381296709436733044624001951476319603542313412522971926667 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (5216596199471256447658641173181492448004947613953723034139301258125169032325930774335217697026162297325353036947916177519 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanH0) - ((q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanP6) / (13 : Rat))) = N3.frac (964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((15715933580998313220578145737582815634201599509293067997497824786381296709436733044624001951476319603542313412522971926667 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (5216596199471256447658641173181492448004947613953723034139301258125169032325930774335217697026162297325353036947916177519 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (964813173868855387313452179172935140793106184389359942105489107926336553979145123099492234374609941049222755380663373120734694362225846283509351 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanH0) + ((q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanP6) / (13 : Rat))) = N3.frac (964813173868855387313452179172935140793106184389359942105489107926336553979145123099492234374609941049222755380663373120734694362225846283509351) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30908138225 : Int) * 68719476736 - (1931758639 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G034082P00AtanUp - q11EdgeS000G034082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((964813173868855387313452179172935140793106184389359942105489107926336553979145123099492234374609941049222755380663373120734694362225846283509351 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanH0) + ((q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P00AtanUp - q11EdgeS000G034082P00AtanDown)) = N3.frac (964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G034082P00AtanSeries.lo = N3.frac (964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dacf10bcc3651360
  have hBridge52 : q11EdgeS000G034082P00AtanSeries.hi = N3.frac (964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_15651ec460386051
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanH0) - ((q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanP6) / (13 : Rat))) = q11EdgeS000G034082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanH0) + ((q11EdgeS000G034082P00AtanDown * q11EdgeS000G034082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P00AtanUp - q11EdgeS000G034082P00AtanDown)) = q11EdgeS000G034082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e83251af1c47a1c9 : q11EdgeS000G034082P00AtanShifted.lo = N3.frac (964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G034082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9929c17121a7a39f : q11EdgeS000G034082P00AtanShifted.hi = N3.frac (964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G034082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P00AtanShifted_exact : atanS q11EdgeS000G034082P00AtanReduced = q11EdgeS000G034082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G034082P00AtanReduced q11EdgeS000G034082P00AtanRatio q11EdgeS000G034082P00AtanIndex q11EdgeS000G034082P00AtanSeries q11EdgeS000G034082P00AtanShifted
    q11EdgeS000G034082P00AtanIndex_exact q11EdgeS000G034082P00AtanRatio_exact q11EdgeS000G034082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P00AtanSeries.lo = N3.frac (964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dacf10bcc3651360
  have hBridge5 : q11EdgeS000G034082P00AtanSeries.hi = N3.frac (964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_15651ec460386051
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G034082P00AtanSeries.lo) = N3.frac (964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G034082P00AtanSeries.hi) = N3.frac (964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G034082P00AtanShifted.lo = N3.frac (964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e83251af1c47a1c9
  have hBridge17 : q11EdgeS000G034082P00AtanShifted.hi = N3.frac (964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9929c17121a7a39f
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G034082P00AtanSeries.lo) = q11EdgeS000G034082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G034082P00AtanSeries.hi) = q11EdgeS000G034082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G034082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0cb94226165dc6b5 : q11EdgeS000G034082P00AtanPositive.lo = N3.frac (1010169231623133295688573196357743181986175583119552817283381100098626542960781376600275292474068170755171892141599564754065284572705516728630052873876946086517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G034082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e3f0095be960d1d9 : q11EdgeS000G034082P00AtanPositive.hi = N3.frac (1010169231623728841014819902180817973172955482272255731865110594327123532277984986446162260828967485968656721157461781359532997059245040595955706384801224398219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G034082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P00AtanPositive_exact : atanP q11EdgeS000G034082P00AtanMagnitude = q11EdgeS000G034082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G034082P00AtanMagnitude q11EdgeS000G034082P00AtanReduced q11EdgeS000G034082P00AtanShifted q11EdgeS000G034082P00AtanPositive
    q11EdgeS000G034082P00AtanReduced_exact q11EdgeS000G034082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P00AtanMagnitude = N3.frac (2695149564667757071071) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (1 : Int) * 75762777925000000000 < (2695149564667757071071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2619386786742757071070 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G034082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G034082P00AtanShifted.lo = N3.frac (964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e83251af1c47a1c9
  have hBridge24 : q11EdgeS000G034082P00AtanShifted.hi = N3.frac (964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9929c17121a7a39f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (964813173900079113906370205510362557524287485744683519120565022333475117156341527302018335922068852829962997204512619895173800335484881518304871 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1010169231623133295688573196357743181986175583119552817283381100098626542960781376600275292474068170755171892141599564754065284572705516728630052873876946086517 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P00AtanShifted.hi) = N3.frac (1010169231623133295688573196357743181986175583119552817283381100098626542960781376600275292474068170755171892141599564754065284572705516728630052873876946086517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (964813173868855387277301167510599333610831801059212199440814820961637253352559765380684812980591240783079696740272068400269997816176787173302681 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1010169231623728841014819902180817973172955482272255731865110594327123532277984986446162260828967485968656721157461781359532997059245040595955706384801224398219 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P00AtanShifted.lo) = N3.frac (1010169231623728841014819902180817973172955482272255731865110594327123532277984986446162260828967485968656721157461781359532997059245040595955706384801224398219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G034082P00AtanPositive.lo = N3.frac (1010169231623133295688573196357743181986175583119552817283381100098626542960781376600275292474068170755171892141599564754065284572705516728630052873876946086517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0cb94226165dc6b5
  have hBridge46 : q11EdgeS000G034082P00AtanPositive.hi = N3.frac (1010169231623728841014819902180817973172955482272255731865110594327123532277984986446162260828967485968656721157461781359532997059245040595955706384801224398219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e3f0095be960d1d9
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (1010169231623133295688573196357743181986175583119552817283381100098626542960781376600275292474068170755171892141599564754065284572705516728630052873876946086517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1010169231623133295688573196357743181986175583119552817283381100098626542960781376600275292474068170755171892141599564754065284572705516728630052873876946086517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P00AtanShifted.hi) = q11EdgeS000G034082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (1010169231623728841014819902180817973172955482272255731865110594327123532277984986446162260828967485968656721157461781359532997059245040595955706384801224398219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1010169231623728841014819902180817973172955482272255731865110594327123532277984986446162260828967485968656721157461781359532997059245040595955706384801224398219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P00AtanShifted.lo) = q11EdgeS000G034082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G034082P00AtanValue_exact : atanI q11EdgeS000G034082P00AtanArgument = q11EdgeS000G034082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G034082P00AtanArgument q11EdgeS000G034082P00AtanMagnitude q11EdgeS000G034082P00AtanPositive q11EdgeS000G034082P00AtanValue
    q11EdgeS000G034082P00AtanMagnitude_exact q11EdgeS000G034082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P00AtanArgument = N3.frac (2695149564667757071071) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (0 : Int) * 75762777925000000000 ≤ (2695149564667757071071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695149564667757071071 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G034082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P00AtanPositive.lo = N3.frac (1010169231623133295688573196357743181986175583119552817283381100098626542960781376600275292474068170755171892141599564754065284572705516728630052873876946086517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0cb94226165dc6b5
  have hBridge10 : q11EdgeS000G034082P00AtanPositive.hi = N3.frac (1010169231623728841014819902180817973172955482272255731865110594327123532277984986446162260828967485968656721157461781359532997059245040595955706384801224398219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e3f0095be960d1d9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1696208825468 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (1010169231623133295688573196357743181986175583119552817283381100098626542960781376600275292474068170755171892141599564754065284572705516728630052873876946086517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 324809258636264391886790734950250618354194530137889189751824833575633196361139984071999005762730364672971493883181952120943513199097017562187819506099596296192 rfl
  have hInt13 : (1010169231623133295688573196357743181986175583119552817283381100098626542960781376600275292474068170755171892141599564754065284572705516728630052873876946086517 : Int) * 1099511627776 < ((1696208825468 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 329999748081647855809095083576052666645000971705315650755769686866204738300220205052566511825299231540719461831903247579377809408121926028212180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS000G034082P00AtanPositive.lo) = N3.frac (1696208825468) 1099511627776 := root129_rdn_cert (1696208825468 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1696208825470 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (1010169231623728841014819902180817973172955482272255731865110594327123532277984986446162260828967485968656721157461781359532997059245040595955706384801224398219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 324809262994256640277686435591613102580503830191566737728152323207619123774180869348580423141126065170982442181398490306854567315110025651110464283618725330943 rfl
  have hInt17 : (1010169231623728841014819902180817973172955482272255731865110594327123532277984986446162260828967485968656721157461781359532997059245040595955706384801224398219 : Int) * 1099511627776 ≤ (1696208825470 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 329999743723655607418199382934690182418691671651638102779442197234218810887179319775985094446903531042708513533686709393466755292108917939289535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS000G034082P00AtanPositive.hi) = N3.frac (1696208825470) 1099511627776 := root129_rup_cert (1696208825470 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G034082P00AtanValue.lo = N3.frac (424052206367) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G034082P00AtanValue.hi = N3.frac (848104412735) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696208825468 : Int) * 274877906944 = (424052206367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G034082P00AtanPositive.lo) = q11EdgeS000G034082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696208825470 : Int) * 549755813888 = (848104412735 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G034082P00AtanPositive.hi) = q11EdgeS000G034082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G034082P00 : EV := ⟨⟨((-446865369343 : Rat) / 1099511627776), ((-446865369339 : Rat) / 1099511627776)⟩, ⟨((1688860471909 : Rat) / 2199023255552), ((1688860471911 : Rat) / 2199023255552)⟩, ⟨((424052206367 : Rat) / 274877906944), ((848104412735 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G034082P00AtU_exact : edge q11EdgeS000G034082P00U q11EdgeS000G034082Y = q11EdgeS000G034082P00 := by
  refine q11Edge082_exact q11EdgeS000G034082P00U q11EdgeS000G034082Y q11EdgeS000G034082P00LogArgument q11EdgeS000G034082P00AtanArgument q11EdgeS000G034082P00LogValue q11EdgeS000G034082P00AtanValue q11EdgeS000G034082P00
    q11EdgeS000G034082P00LogArgument_exact q11EdgeS000G034082P00AtanArgument_exact q11EdgeS000G034082P00LogValue_exact q11EdgeS000G034082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P00U = N3.frac (2695149564667757071071) (1250875650505354645000) := rfl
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
  have hInt18 : (0 : Int) * 1250875650505354645000 ≤ (2695149564667757071071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695149564667757071071 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G034082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250175130101070929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250175130101070928 rfl
  have hInt22 : (0 : Int) * 250175130101070929 ≤ (15152555585000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15152555585000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G034082P00LogValue.lo = N3.frac (1688860471909) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G034082P00LogValue.hi = N3.frac (1688860471911) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1688860471909 : Int) * (2199023255552 : Int) = (1688860471909 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P00LogValue.lo) = N3.frac (1688860471909) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1688860471911 : Int) * (2199023255552 : Int) = (1688860471911 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P00LogValue.hi) = N3.frac (1688860471911) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G034082P00AtanValue.lo = N3.frac (424052206367) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G034082P00AtanValue.hi = N3.frac (848104412735) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1688860471909 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-510162783643 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P00LogValue.lo) - (1 : Rat)) = N3.frac (-510162783643) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2695149564667757071071 : Int) * (-510162783643 : Int) * (2750704645265010725456225239040000 : Int) = (-1374965004245122587826877947291653 : Int) * 1250875650505354645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1374965004245122587826877947291653) (2750704645265010725456225239040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074494002056644814631337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15152555585000000 : Int) * (424052206367 : Int) * (1074494002056644814631337984 : Int) = (100398041061216537651484375 : Int) * 250175130101070929 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G034082Y * q11EdgeS000G034082P00AtanValue.lo) = N3.frac (100398041061216537651484375) (1074494002056644814631337984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074494002056644814631337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1374965004245122587826877947291653 : Int) * 1074494002056644814631337984 + (100398041061216537651484375 : Int) * 2750704645265010725456225239040000) * (2750704645265010725456225239040000 : Int) = (-1117946019128408251439077947291653 : Int) * 2750704645265010725456225239040000 * 1074494002056644814631337984 := rfl
  have hBridge57 : ((q11EdgeS000G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P00AtanValue.lo)) = N3.frac (-1117946019128408251439077947291653) (2750704645265010725456225239040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1688860471911 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-510162783641 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P00LogValue.hi) - (1 : Rat)) = N3.frac (-510162783641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2695149564667757071071 : Int) * (-510162783641 : Int) * (2750704645265010725456225239040000 : Int) = (-1374965004239732288697542433149511 : Int) * 1250875650505354645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1374965004239732288697542433149511) (2750704645265010725456225239040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15152555585000000 : Int) * (848104412735 : Int) * (2148988004113289629262675968 : Int) = (200796082122669833983984375 : Int) * 250175130101070929 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G034082Y * q11EdgeS000G034082P00AtanValue.hi) = N3.frac (200796082122669833983984375) (2148988004113289629262675968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1374965004239732288697542433149511 : Int) * 2148988004113289629262675968 + (200796082122669833983984375 : Int) * 2750704645265010725456225239040000) * (2750704645265010725456225239040000 : Int) = (-1117946019122714901198042433149511 : Int) * 2750704645265010725456225239040000 * 2148988004113289629262675968 := rfl
  have hBridge77 : ((q11EdgeS000G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P00AtanValue.hi)) = N3.frac (-1117946019122714901198042433149511) (2750704645265010725456225239040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2750704645265010725456225239040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-446865369343 : Int) * 2750704645265010725456225239040000 ≤ (-1117946019128408251439077947291653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2279424642201975299017942102966272 rfl
  have hInt80 : (-1117946019128408251439077947291653 : Int) * 1099511627776 < ((-446865369343 : Int)+1) * 2750704645265010725456225239040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471280003063035426438283136073727 rfl
  have hBridge81 : (rdn ((q11EdgeS000G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P00AtanValue.lo))) = N3.frac (-446865369343) 1099511627776 := root129_rdn_cert (-446865369343 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2750704645265010725456225239040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-446865369339 : Int)-1) * 2750704645265010725456225239040000 < (-1117946019122714901198042433149511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287215497426783228900885045182463 rfl
  have hInt84 : (-1117946019122714901198042433149511 : Int) * 1099511627776 ≤ (-446865369339 : Int) * 2750704645265010725456225239040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2463489147838227496555340193857536 rfl
  have hBridge85 : (rup ((q11EdgeS000G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P00AtanValue.hi))) = N3.frac (-446865369339) 1099511627776 := root129_rup_cert (-446865369339 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G034082P00.g.lo = N3.frac (-446865369343) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-446865369343 : Int) * 1099511627776 = (-446865369343 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P00AtanValue.lo))) = q11EdgeS000G034082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G034082P00.g.hi = N3.frac (-446865369339) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-446865369339 : Int) * 1099511627776 = (-446865369339 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P00AtanValue.hi))) = q11EdgeS000G034082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G034082P00.l.lo = N3.frac (1688860471909) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1688860471909 : Int) * 2199023255552 = (1688860471909 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P00LogValue.lo) = q11EdgeS000G034082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G034082P00.l.hi = N3.frac (1688860471911) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1688860471911 : Int) * 2199023255552 = (1688860471911 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P00LogValue.hi) = q11EdgeS000G034082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G034082P00.a.lo = N3.frac (424052206367) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (424052206367 : Int) * 274877906944 = (424052206367 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G034082P00AtanValue.lo = q11EdgeS000G034082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G034082P00.a.hi = N3.frac (848104412735) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (848104412735 : Int) * 549755813888 = (848104412735 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G034082P00AtanValue.hi = q11EdgeS000G034082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G034082P00_exact : edge (q11EdgeS000G034082X - pinnedEdge 0) q11EdgeS000G034082Y = q11EdgeS000G034082P00 := by
  rw [q11EdgeS000G034082P00U_exact]
  exact q11EdgeS000G034082P00AtU_exact

end Li2Lean.P0.Q11Data
end
