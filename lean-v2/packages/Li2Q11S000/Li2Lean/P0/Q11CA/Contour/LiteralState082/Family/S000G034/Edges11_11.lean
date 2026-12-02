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
def q11EdgeS000G034082F02U : Rat := ((6135057603557482344821 : Rat) / 1250875650505354645000)
def q11EdgeS000G034082F02LogArgument : Rat := ((37644671797487391072881099012913120345522041 : Rat) / 1564689893027194140345171817223076025000000)
def q11EdgeS000G034082F02AtanArgument : Rat := ((6135057603557482344821 : Rat) / 75762777925000000000)
theorem q11EdgeS000G034082F02U_exact : q11EdgeS000G034082X + frequencyEdge 2 = q11EdgeS000G034082F02U := by
  have hBridge1 : q11EdgeS000G034082X = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007868477294095732321 : Int) * 2 + (5 : Int) * 1250875650505354645000) * (1250875650505354645000 : Int) = (6135057603557482344821 : Int) * 1250875650505354645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G034082X + frequencyEdge 2) = N3.frac (6135057603557482344821) (1250875650505354645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G034082F02U = N3.frac (6135057603557482344821) (1250875650505354645000) := rfl
  have hInt9 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6135057603557482344821 : Int) * 1250875650505354645000 = (6135057603557482344821 : Int) * 1250875650505354645000 := rfl
  have hBridge12 : (q11EdgeS000G034082X + frequencyEdge 2) = q11EdgeS000G034082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G034082F02LogArgument_exact : q11EdgeS000G034082F02U ^ 2 + q11EdgeS000G034082Y ^ 2 = q11EdgeS000G034082F02LogArgument := by
  have hBridge1 : q11EdgeS000G034082F02U = N3.frac (6135057603557482344821) (1250875650505354645000) := rfl
  have hInt2 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6135057603557482344821 : Int) * (6135057603557482344821 : Int) * (1564689893027194140345171817223076025000000 : Int) = (37638931798968478205575474012913120345522041 : Int) * 1250875650505354645000 * 1250875650505354645000 := rfl
  have hBridge6 : (q11EdgeS000G034082F02U * q11EdgeS000G034082F02U) = N3.frac (37638931798968478205575474012913120345522041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F02U ^ 2) = (q11EdgeS000G034082F02U * q11EdgeS000G034082F02U) := pow_two q11EdgeS000G034082F02U
  have hBridge8 : (q11EdgeS000G034082F02U ^ 2) = N3.frac (37638931798968478205575474012913120345522041) (1564689893027194140345171817223076025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((37638931798968478205575474012913120345522041 : Int) * 62587595721087765613806872688923041 + (229599940756514692225000000000000 : Int) * 1564689893027194140345171817223076025000000) * (1564689893027194140345171817223076025000000 : Int) = (37644671797487391072881099012913120345522041 : Int) * 1564689893027194140345171817223076025000000 * 62587595721087765613806872688923041 := rfl
  have hBridge21 : ((q11EdgeS000G034082F02U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = N3.frac (37644671797487391072881099012913120345522041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G034082F02LogArgument = N3.frac (37644671797487391072881099012913120345522041) (1564689893027194140345171817223076025000000) := rfl
  have hInt23 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37644671797487391072881099012913120345522041 : Int) * 1564689893027194140345171817223076025000000 = (37644671797487391072881099012913120345522041 : Int) * 1564689893027194140345171817223076025000000 := rfl
  have hBridge26 : ((q11EdgeS000G034082F02U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = q11EdgeS000G034082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G034082F02AtanArgument_exact : q11EdgeS000G034082F02U / q11EdgeS000G034082Y = q11EdgeS000G034082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G034082F02U = N3.frac (6135057603557482344821) (1250875650505354645000) := rfl
  have hBridge2 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15152555585000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6135057603557482344821 : Int) * 250175130101070929 * (75762777925000000000 : Int) = (6135057603557482344821 : Int) * 1250875650505354645000 * (15152555585000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G034082F02U / q11EdgeS000G034082Y) = N3.frac (6135057603557482344821) (75762777925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G034082F02AtanArgument = N3.frac (6135057603557482344821) (75762777925000000000) := rfl
  have hInt10 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6135057603557482344821 : Int) * 75762777925000000000 = (6135057603557482344821 : Int) * 75762777925000000000 := rfl
  have hBridge13 : (q11EdgeS000G034082F02U / q11EdgeS000G034082Y) = q11EdgeS000G034082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G034082F02LogK : Int := 5
def q11EdgeS000G034082F02LogDown : Rat := ((6458253923 : Rat) / 8589934592)
def q11EdgeS000G034082F02LogUp : Rat := ((826656502145 : Rat) / 1099511627776)
def q11EdgeS000G034082F02LogY : Rat := ((-2131680669 : Rat) / 15048188515)
theorem q11EdgeS000G034082F02LogK_exact : logRed q11EdgeS000G034082F02LogArgument = q11EdgeS000G034082F02LogK := by
  have hBridge1 : q11EdgeS000G034082F02LogArgument = N3.frac (37644671797487391072881099012913120345522041) (1564689893027194140345171817223076025000000) := rfl
  have hInt2 : (1564689893027194140345171817223076025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-740821664033273803929879500214152692264439 : Int) * 37644671797487391072881099012913120345522041 + (17823332615158888415897418943473317257590155 : Int) * 1564689893027194140345171817223076025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G034082F02LogArgument.num = (37644671797487391072881099012913120345522041 : Int) ∧ q11EdgeS000G034082F02LogArgument.den = (1564689893027194140345171817223076025000000 : Nat) := N3.canonical hInt2 (-740821664033273803929879500214152692264439) (17823332615158888415897418943473317257590155) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37644671797487391072881099012913120345522041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37644671797487391072881099012913120345522041 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37644671797487391072881099012913120345522041 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564689893027194140345171817223076025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564689893027194140345171817223076025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564689893027194140345171817223076025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25035038288435106245522749075569216400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37644671797487391072881099012913120345522041 : Int) * 1 * (25035038288435106245522749075569216400000000 : Int) = (37644671797487391072881099012913120345522041 : Int) * 1564689893027194140345171817223076025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G034082F02LogArgument / pow2z (4 : Int)) = N3.frac (37644671797487391072881099012913120345522041) (25035038288435106245522749075569216400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25035038288435106245522749075569216400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25035038288435106245522749075569216399999999 rfl
  have hInt41 : (4 : Int) * 25035038288435106245522749075569216400000000 < (37644671797487391072881099012913120345522041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12793862238721748236552300736462495436566122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G034082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G034082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G034082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37644671797487391072881099012913120345522041 : Int) - (Nat.log2 1564689893027194140345171817223076025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G034082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G034082F02LogDown_exact : rdn (q11EdgeS000G034082F02LogArgument / pow2z q11EdgeS000G034082F02LogK) = q11EdgeS000G034082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G034082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G034082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F02LogArgument = N3.frac (37644671797487391072881099012913120345522041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50070076576870212491045498151138432800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37644671797487391072881099012913120345522041 : Int) * 1 * (50070076576870212491045498151138432800000000 : Int) = (37644671797487391072881099012913120345522041 : Int) * 1564689893027194140345171817223076025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F02LogArgument / pow2z q11EdgeS000G034082F02LogK) = N3.frac (37644671797487391072881099012913120345522041) (50070076576870212491045498151138432800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50070076576870212491045498151138432800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826656502144 : Int) * 50070076576870212491045498151138432800000000 ≤ (37644671797487391072881099012913120345522041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30886192465299802613815884798322929195810816 rfl
  have hInt18 : (37644671797487391072881099012913120345522041 : Int) * 1099511627776 < ((826656502144 : Int)+1) * 50070076576870212491045498151138432800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19183884111570409877229613352815503604189183 rfl
  have hBridge19 : (rdn (q11EdgeS000G034082F02LogArgument / pow2z q11EdgeS000G034082F02LogK)) = N3.frac (826656502144) 1099511627776 := root129_rdn_cert (826656502144 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082F02LogDown = N3.frac (6458253923) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826656502144 : Int) * 8589934592 = (6458253923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G034082F02LogArgument / pow2z q11EdgeS000G034082F02LogK)) = q11EdgeS000G034082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082F02LogUp_exact : rup (q11EdgeS000G034082F02LogArgument / pow2z q11EdgeS000G034082F02LogK) = q11EdgeS000G034082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G034082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G034082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F02LogArgument = N3.frac (37644671797487391072881099012913120345522041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50070076576870212491045498151138432800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37644671797487391072881099012913120345522041 : Int) * 1 * (50070076576870212491045498151138432800000000 : Int) = (37644671797487391072881099012913120345522041 : Int) * 1564689893027194140345171817223076025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F02LogArgument / pow2z q11EdgeS000G034082F02LogK) = N3.frac (37644671797487391072881099012913120345522041) (50070076576870212491045498151138432800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50070076576870212491045498151138432800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826656502145 : Int)-1) * 50070076576870212491045498151138432800000000 < (37644671797487391072881099012913120345522041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30886192465299802613815884798322929195810815 rfl
  have hInt18 : (37644671797487391072881099012913120345522041 : Int) * 1099511627776 ≤ (826656502145 : Int) * 50070076576870212491045498151138432800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19183884111570409877229613352815503604189184 rfl
  have hBridge19 : (rup (q11EdgeS000G034082F02LogArgument / pow2z q11EdgeS000G034082F02LogK)) = N3.frac (826656502145) 1099511627776 := root129_rup_cert (826656502145 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082F02LogUp = N3.frac (826656502145) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826656502145 : Int) * 1099511627776 = (826656502145 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G034082F02LogArgument / pow2z q11EdgeS000G034082F02LogK)) = q11EdgeS000G034082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082F02LogY_exact : logCoordinate q11EdgeS000G034082F02LogDown = q11EdgeS000G034082F02LogY := by
  have hBridge1 : q11EdgeS000G034082F02LogDown = N3.frac (6458253923) (8589934592) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((6458253923 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (-2131680669 : Int) * 8589934592 * 1 := rfl
  have hBridge7 : (q11EdgeS000G034082F02LogDown - (1 : Rat)) = N3.frac (-2131680669) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((6458253923 : Int) * 1 + (1 : Int) * 8589934592) * (8589934592 : Int) = (15048188515 : Int) * 8589934592 * 1 := rfl
  have hBridge13 : (q11EdgeS000G034082F02LogDown + (1 : Rat)) = N3.frac (15048188515) (8589934592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-2131680669 : Int) * 8589934592 * (15048188515 : Int) = (-2131680669 : Int) * 8589934592 * (15048188515 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G034082F02LogDown - (1 : Rat)) / (q11EdgeS000G034082F02LogDown + (1 : Rat))) = N3.frac (-2131680669) (15048188515) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G034082F02LogDown = ((q11EdgeS000G034082F02LogDown - (1 : Rat)) / (q11EdgeS000G034082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G034082F02LogDown = N3.frac (-2131680669) (15048188515) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G034082F02LogY = N3.frac (-2131680669) (15048188515) := rfl
  have hInt23 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-2131680669 : Int) * 15048188515 = (-2131680669 : Int) * 15048188515 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G034082F02LogDown = q11EdgeS000G034082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G034082F02LogH0 : Rat := ((46159753805567746995151072018971425036765277158380901734421678930606147976576646898030596923504381505532 : Rat) / 45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125)
def q11EdgeS000G034082F02LogH1 : Rat := ((204945043812415864767246563583120333325089339596799771505247279392733562223481506061 : Rat) / 607415353415379194151590305560055616095930424569965620316556580640335302504215234375)
def q11EdgeS000G034082F02LogH2 : Rat := ((181427914958914852079291546179021424219760011386498226047501792 : Rat) / 894120524426414082597025991489269071126878354513743938036453125)
def q11EdgeS000G034082F02LogH3 : Rat := ((573013704849635112001935510666579256527847 : Rat) / 3948458864459406519349912217550739337148125)
def q11EdgeS000G034082F02LogH4 : Rat := ((2531824315684051545524 : Rat) / 22418349780714812617275)
def q11EdgeS000G034082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082F02LogP1 : Rat := ((4544062474588287561 : Rat) / 226447977582977905225)
def q11EdgeS000G034082F02LogP2 : Rat := ((20648503772961431536068254082427328721 : Rat) / 51278686551420863887661197630529082300625)
def q11EdgeS000G034082F02LogP3 : Rat := ((93828091151108714815262709184077403996837981927022339481 : Rat) / 11611954862680702371389947941419078845803614993684986208265625)
def q11EdgeS000G034082F02LogP4 : Rat := ((426360708062002473382974547539456754573522284364983887495310788079791495841 : Rat) / 2629503694438870970353204785974266736346019153982535152885526323118334642875390625)
def q11EdgeS000G034082F02LogP5 : Rat := ((1937409694143437405646786943813611988300436051798713222630304408059661836451863583110843533801 : Rat) / 595445793652651036965881679361165080996670892132996195858778208114524461561272890010059322266103515625)
def q11EdgeS000G034082F02LogP6 : Rat := ((8803710689060765511992879025580696605095292336012877016591108500540324289055805819632212005643673618826411349361 : Rat) / 134837495732934009466536227110992226183914402393158855395342157283863388332049074985733345579796409658545368187070556640625)
theorem q11EdgeS000G034082F02LogH6_exact : hsum (q11EdgeS000G034082F02LogY ^ 2) 6 0 = q11EdgeS000G034082F02LogH6 := by
  have hBridge1 : q11EdgeS000G034082F02LogY = N3.frac (-2131680669) (15048188515) := rfl
  have hInt2 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2131680669 : Int) * (-2131680669 : Int) * (226447977582977905225 : Int) = (4544062474588287561 : Int) * 15048188515 * 15048188515 := rfl
  have hBridge6 : (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) = N3.frac (4544062474588287561) (226447977582977905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F02LogY ^ 2) = (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) := pow_two q11EdgeS000G034082F02LogY
  have hBridge8 : (q11EdgeS000G034082F02LogY ^ 2) = N3.frac (4544062474588287561) (226447977582977905225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G034082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G034082F02LogH5_exact : hsum (q11EdgeS000G034082F02LogY ^ 2) 5 1 = q11EdgeS000G034082F02LogH5 := by
  have hBridge1 : q11EdgeS000G034082F02LogY = N3.frac (-2131680669) (15048188515) := rfl
  have hInt2 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2131680669 : Int) * (-2131680669 : Int) * (226447977582977905225 : Int) = (4544062474588287561 : Int) * 15048188515 * 15048188515 := rfl
  have hBridge6 : (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) = N3.frac (4544062474588287561) (226447977582977905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F02LogY ^ 2) = (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) := pow_two q11EdgeS000G034082F02LogY
  have hBridge8 : (q11EdgeS000G034082F02LogY ^ 2) = N3.frac (4544062474588287561) (226447977582977905225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4544062474588287561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 226447977582977905225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH6)) = q11EdgeS000G034082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F02LogY ^ 2) 5 0 q11EdgeS000G034082F02LogH6 q11EdgeS000G034082F02LogH5 q11EdgeS000G034082F02LogH6_exact hBridge32
theorem q11EdgeS000G034082F02LogH4_exact : hsum (q11EdgeS000G034082F02LogY ^ 2) 4 2 = q11EdgeS000G034082F02LogH4 := by
  have hBridge1 : q11EdgeS000G034082F02LogY = N3.frac (-2131680669) (15048188515) := rfl
  have hInt2 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2131680669 : Int) * (-2131680669 : Int) * (226447977582977905225 : Int) = (4544062474588287561 : Int) * 15048188515 * 15048188515 := rfl
  have hBridge6 : (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) = N3.frac (4544062474588287561) (226447977582977905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F02LogY ^ 2) = (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) := pow_two q11EdgeS000G034082F02LogY
  have hBridge8 : (q11EdgeS000G034082F02LogY ^ 2) = N3.frac (4544062474588287561) (226447977582977905225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F02LogH4 = N3.frac (2531824315684051545524) (22418349780714812617275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2490927753412756957475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4544062474588287561 : Int) * (1 : Int) * (2490927753412756957475 : Int) = (4544062474588287561 : Int) * 226447977582977905225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH5) = N3.frac (4544062474588287561) (2490927753412756957475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2490927753412756957475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22418349780714812617275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2490927753412756957475 + (4544062474588287561 : Int) * 9) * (22418349780714812617275 : Int) = (2531824315684051545524 : Int) * 9 * 2490927753412756957475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH5)) = N3.frac (2531824315684051545524) (22418349780714812617275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22418349780714812617275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22418349780714812617275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2531824315684051545524 : Int) * 22418349780714812617275 = (2531824315684051545524 : Int) * 22418349780714812617275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH5)) = q11EdgeS000G034082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F02LogY ^ 2) 4 1 q11EdgeS000G034082F02LogH5 q11EdgeS000G034082F02LogH4 q11EdgeS000G034082F02LogH5_exact hBridge32
theorem q11EdgeS000G034082F02LogH3_exact : hsum (q11EdgeS000G034082F02LogY ^ 2) 3 3 = q11EdgeS000G034082F02LogH3 := by
  have hBridge1 : q11EdgeS000G034082F02LogY = N3.frac (-2131680669) (15048188515) := rfl
  have hInt2 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2131680669 : Int) * (-2131680669 : Int) * (226447977582977905225 : Int) = (4544062474588287561 : Int) * 15048188515 * 15048188515 := rfl
  have hBridge6 : (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) = N3.frac (4544062474588287561) (226447977582977905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F02LogY ^ 2) = (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) := pow_two q11EdgeS000G034082F02LogY
  have hBridge8 : (q11EdgeS000G034082F02LogY ^ 2) = N3.frac (4544062474588287561) (226447977582977905225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F02LogH3 = N3.frac (573013704849635112001935510666579256527847) (3948458864459406519349912217550739337148125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F02LogH4 = N3.frac (2531824315684051545524) (22418349780714812617275) := rfl
  have hInt19 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22418349780714812617275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (564065552065629502764273173935819905306875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4544062474588287561 : Int) * (2531824315684051545524 : Int) * (564065552065629502764273173935819905306875 : Int) = (1278307540572229891094619532965621602996 : Int) * 226447977582977905225 * 22418349780714812617275 := rfl
  have hBridge23 : ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH4) = N3.frac (1278307540572229891094619532965621602996) (564065552065629502764273173935819905306875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (564065552065629502764273173935819905306875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3948458864459406519349912217550739337148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 564065552065629502764273173935819905306875 + (1278307540572229891094619532965621602996 : Int) * 7) * (3948458864459406519349912217550739337148125 : Int) = (573013704849635112001935510666579256527847 : Int) * 7 * 564065552065629502764273173935819905306875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH4)) = N3.frac (573013704849635112001935510666579256527847) (3948458864459406519349912217550739337148125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3948458864459406519349912217550739337148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3948458864459406519349912217550739337148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (573013704849635112001935510666579256527847 : Int) * 3948458864459406519349912217550739337148125 = (573013704849635112001935510666579256527847 : Int) * 3948458864459406519349912217550739337148125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH4)) = q11EdgeS000G034082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F02LogY ^ 2) 3 2 q11EdgeS000G034082F02LogH4 q11EdgeS000G034082F02LogH3 q11EdgeS000G034082F02LogH4_exact hBridge32
theorem q11EdgeS000G034082F02LogH2_exact : hsum (q11EdgeS000G034082F02LogY ^ 2) 2 4 = q11EdgeS000G034082F02LogH2 := by
  have hBridge1 : q11EdgeS000G034082F02LogY = N3.frac (-2131680669) (15048188515) := rfl
  have hInt2 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2131680669 : Int) * (-2131680669 : Int) * (226447977582977905225 : Int) = (4544062474588287561 : Int) * 15048188515 * 15048188515 := rfl
  have hBridge6 : (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) = N3.frac (4544062474588287561) (226447977582977905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F02LogY ^ 2) = (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) := pow_two q11EdgeS000G034082F02LogY
  have hBridge8 : (q11EdgeS000G034082F02LogY ^ 2) = N3.frac (4544062474588287561) (226447977582977905225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F02LogH2 = N3.frac (181427914958914852079291546179021424219760011386498226047501792) (894120524426414082597025991489269071126878354513743938036453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F02LogH3 = N3.frac (573013704849635112001935510666579256527847) (3948458864459406519349912217550739337148125) := rfl
  have hInt19 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3948458864459406519349912217550739337148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (894120524426414082597025991489269071126878354513743938036453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4544062474588287561 : Int) * (573013704849635112001935510666579256527847 : Int) * (894120524426414082597025991489269071126878354513743938036453125 : Int) = (2603810073632035559886347881167609994384340483749438440211167 : Int) * 226447977582977905225 * 3948458864459406519349912217550739337148125 := rfl
  have hBridge23 : ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH3) = N3.frac (2603810073632035559886347881167609994384340483749438440211167) (894120524426414082597025991489269071126878354513743938036453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (894120524426414082597025991489269071126878354513743938036453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (894120524426414082597025991489269071126878354513743938036453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 894120524426414082597025991489269071126878354513743938036453125 + (2603810073632035559886347881167609994384340483749438440211167 : Int) * 5) * (894120524426414082597025991489269071126878354513743938036453125 : Int) = (181427914958914852079291546179021424219760011386498226047501792 : Int) * 5 * 894120524426414082597025991489269071126878354513743938036453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH3)) = N3.frac (181427914958914852079291546179021424219760011386498226047501792) (894120524426414082597025991489269071126878354513743938036453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (894120524426414082597025991489269071126878354513743938036453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (894120524426414082597025991489269071126878354513743938036453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181427914958914852079291546179021424219760011386498226047501792 : Int) * 894120524426414082597025991489269071126878354513743938036453125 = (181427914958914852079291546179021424219760011386498226047501792 : Int) * 894120524426414082597025991489269071126878354513743938036453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH3)) = q11EdgeS000G034082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F02LogY ^ 2) 2 3 q11EdgeS000G034082F02LogH3 q11EdgeS000G034082F02LogH2 q11EdgeS000G034082F02LogH3_exact hBridge32
theorem q11EdgeS000G034082F02LogH1_exact : hsum (q11EdgeS000G034082F02LogY ^ 2) 1 5 = q11EdgeS000G034082F02LogH1 := by
  have hBridge1 : q11EdgeS000G034082F02LogY = N3.frac (-2131680669) (15048188515) := rfl
  have hInt2 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2131680669 : Int) * (-2131680669 : Int) * (226447977582977905225 : Int) = (4544062474588287561 : Int) * 15048188515 * 15048188515 := rfl
  have hBridge6 : (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) = N3.frac (4544062474588287561) (226447977582977905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F02LogY ^ 2) = (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) := pow_two q11EdgeS000G034082F02LogY
  have hBridge8 : (q11EdgeS000G034082F02LogY ^ 2) = N3.frac (4544062474588287561) (226447977582977905225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F02LogH1 = N3.frac (204945043812415864767246563583120333325089339596799771505247279392733562223481506061) (607415353415379194151590305560055616095930424569965620316556580640335302504215234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F02LogH2 = N3.frac (181427914958914852079291546179021424219760011386498226047501792) (894120524426414082597025991489269071126878354513743938036453125) := rfl
  have hInt19 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (894120524426414082597025991489269071126878354513743938036453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (202471784471793064717196768520018538698643474856655206772185526880111767501405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4544062474588287561 : Int) * (181427914958914852079291546179021424219760011386498226047501792 : Int) * (202471784471793064717196768520018538698643474856655206772185526880111767501405078125 : Int) = (824419780207600016683265021033931542148621580048188244353917504207264907358809312 : Int) * 226447977582977905225 * 894120524426414082597025991489269071126878354513743938036453125 := rfl
  have hBridge23 : ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH2) = N3.frac (824419780207600016683265021033931542148621580048188244353917504207264907358809312) (202471784471793064717196768520018538698643474856655206772185526880111767501405078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (202471784471793064717196768520018538698643474856655206772185526880111767501405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (607415353415379194151590305560055616095930424569965620316556580640335302504215234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 202471784471793064717196768520018538698643474856655206772185526880111767501405078125 + (824419780207600016683265021033931542148621580048188244353917504207264907358809312 : Int) * 3) * (607415353415379194151590305560055616095930424569965620316556580640335302504215234375 : Int) = (204945043812415864767246563583120333325089339596799771505247279392733562223481506061 : Int) * 3 * 202471784471793064717196768520018538698643474856655206772185526880111767501405078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH2)) = N3.frac (204945043812415864767246563583120333325089339596799771505247279392733562223481506061) (607415353415379194151590305560055616095930424569965620316556580640335302504215234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (607415353415379194151590305560055616095930424569965620316556580640335302504215234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (607415353415379194151590305560055616095930424569965620316556580640335302504215234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (204945043812415864767246563583120333325089339596799771505247279392733562223481506061 : Int) * 607415353415379194151590305560055616095930424569965620316556580640335302504215234375 = (204945043812415864767246563583120333325089339596799771505247279392733562223481506061 : Int) * 607415353415379194151590305560055616095930424569965620316556580640335302504215234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH2)) = q11EdgeS000G034082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F02LogY ^ 2) 1 4 q11EdgeS000G034082F02LogH2 q11EdgeS000G034082F02LogH1 q11EdgeS000G034082F02LogH2_exact hBridge32
theorem q11EdgeS000G034082F02LogH0_exact : hsum (q11EdgeS000G034082F02LogY ^ 2) 0 6 = q11EdgeS000G034082F02LogH0 := by
  have hBridge1 : q11EdgeS000G034082F02LogY = N3.frac (-2131680669) (15048188515) := rfl
  have hInt2 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2131680669 : Int) * (-2131680669 : Int) * (226447977582977905225 : Int) = (4544062474588287561 : Int) * 15048188515 * 15048188515 := rfl
  have hBridge6 : (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) = N3.frac (4544062474588287561) (226447977582977905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F02LogY ^ 2) = (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) := pow_two q11EdgeS000G034082F02LogY
  have hBridge8 : (q11EdgeS000G034082F02LogY ^ 2) = N3.frac (4544062474588287561) (226447977582977905225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F02LogH0 = N3.frac (46159753805567746995151072018971425036765277158380901734421678930606147976576646898030596923504381505532) (45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F02LogH1 = N3.frac (204945043812415864767246563583120333325089339596799771505247279392733562223481506061) (607415353415379194151590305560055616095930424569965620316556580640335302504215234375) := rfl
  have hInt19 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (607415353415379194151590305560055616095930424569965620316556580640335302504215234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4544062474588287561 : Int) * (204945043812415864767246563583120333325089339596799771505247279392733562223481506061 : Int) * (45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125 : Int) = (310427694313617148778182708161713800021618464140194653295756905787764436358634367256029109014410802407 : Int) * 226447977582977905225 * 607415353415379194151590305560055616095930424569965620316556580640335302504215234375 := rfl
  have hBridge23 : ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH1) = N3.frac (310427694313617148778182708161713800021618464140194653295756905787764436358634367256029109014410802407) (45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125 + (310427694313617148778182708161713800021618464140194653295756905787764436358634367256029109014410802407 : Int) * 1) * (45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125 : Int) = (46159753805567746995151072018971425036765277158380901734421678930606147976576646898030596923504381505532 : Int) * 1 * 45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH1)) = N3.frac (46159753805567746995151072018971425036765277158380901734421678930606147976576646898030596923504381505532) (45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46159753805567746995151072018971425036765277158380901734421678930606147976576646898030596923504381505532 : Int) * 45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125 = (46159753805567746995151072018971425036765277158380901734421678930606147976576646898030596923504381505532 : Int) * 45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082F02LogY ^ 2) * q11EdgeS000G034082F02LogH1)) = q11EdgeS000G034082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F02LogY ^ 2) 0 5 q11EdgeS000G034082F02LogH1 q11EdgeS000G034082F02LogH0 q11EdgeS000G034082F02LogH1_exact hBridge32
theorem q11EdgeS000G034082F02LogP0_exact : (q11EdgeS000G034082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G034082F02LogP0 := by
  have hBridge1 : q11EdgeS000G034082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G034082F02LogP1_exact : (q11EdgeS000G034082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G034082F02LogP1 := by
  have hBridge1 : q11EdgeS000G034082F02LogP1 = N3.frac (4544062474588287561) (226447977582977905225) := rfl
  have hBridge2 : q11EdgeS000G034082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082F02LogY = N3.frac (-2131680669) (15048188515) := rfl
  have hInt4 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2131680669 : Int) * (-2131680669 : Int) * (226447977582977905225 : Int) = (4544062474588287561 : Int) * 15048188515 * 15048188515 := rfl
  have hBridge8 : (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) = N3.frac (4544062474588287561) (226447977582977905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F02LogY ^ 2) = (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) := pow_two q11EdgeS000G034082F02LogY
  have hBridge10 : (q11EdgeS000G034082F02LogY ^ 2) = N3.frac (4544062474588287561) (226447977582977905225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4544062474588287561 : Int) * (226447977582977905225 : Int) = (4544062474588287561 : Int) * 1 * 226447977582977905225 := rfl
  have hBridge15 : (q11EdgeS000G034082F02LogP0 * (q11EdgeS000G034082F02LogY ^ 2)) = N3.frac (4544062474588287561) (226447977582977905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4544062474588287561 : Int) * 226447977582977905225 = (4544062474588287561 : Int) * 226447977582977905225 := rfl
  have hBridge19 : (q11EdgeS000G034082F02LogP0 * (q11EdgeS000G034082F02LogY ^ 2)) = q11EdgeS000G034082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F02LogY ^ 2) 0 q11EdgeS000G034082F02LogP0 q11EdgeS000G034082F02LogP1 q11EdgeS000G034082F02LogP0_exact hBridge19
theorem q11EdgeS000G034082F02LogP2_exact : (q11EdgeS000G034082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G034082F02LogP2 := by
  have hBridge1 : q11EdgeS000G034082F02LogP2 = N3.frac (20648503772961431536068254082427328721) (51278686551420863887661197630529082300625) := rfl
  have hBridge2 : q11EdgeS000G034082F02LogP1 = N3.frac (4544062474588287561) (226447977582977905225) := rfl
  have hBridge3 : q11EdgeS000G034082F02LogY = N3.frac (-2131680669) (15048188515) := rfl
  have hInt4 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2131680669 : Int) * (-2131680669 : Int) * (226447977582977905225 : Int) = (4544062474588287561 : Int) * 15048188515 * 15048188515 := rfl
  have hBridge8 : (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) = N3.frac (4544062474588287561) (226447977582977905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F02LogY ^ 2) = (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) := pow_two q11EdgeS000G034082F02LogY
  have hBridge10 : (q11EdgeS000G034082F02LogY ^ 2) = N3.frac (4544062474588287561) (226447977582977905225) := hBridge9.trans hBridge8
  have hInt11 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51278686551420863887661197630529082300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4544062474588287561 : Int) * (4544062474588287561 : Int) * (51278686551420863887661197630529082300625 : Int) = (20648503772961431536068254082427328721 : Int) * 226447977582977905225 * 226447977582977905225 := rfl
  have hBridge15 : (q11EdgeS000G034082F02LogP1 * (q11EdgeS000G034082F02LogY ^ 2)) = N3.frac (20648503772961431536068254082427328721) (51278686551420863887661197630529082300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51278686551420863887661197630529082300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51278686551420863887661197630529082300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20648503772961431536068254082427328721 : Int) * 51278686551420863887661197630529082300625 = (20648503772961431536068254082427328721 : Int) * 51278686551420863887661197630529082300625 := rfl
  have hBridge19 : (q11EdgeS000G034082F02LogP1 * (q11EdgeS000G034082F02LogY ^ 2)) = q11EdgeS000G034082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F02LogY ^ 2) 1 q11EdgeS000G034082F02LogP1 q11EdgeS000G034082F02LogP2 q11EdgeS000G034082F02LogP1_exact hBridge19
theorem q11EdgeS000G034082F02LogP3_exact : (q11EdgeS000G034082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G034082F02LogP3 := by
  have hBridge1 : q11EdgeS000G034082F02LogP3 = N3.frac (93828091151108714815262709184077403996837981927022339481) (11611954862680702371389947941419078845803614993684986208265625) := rfl
  have hBridge2 : q11EdgeS000G034082F02LogP2 = N3.frac (20648503772961431536068254082427328721) (51278686551420863887661197630529082300625) := rfl
  have hBridge3 : q11EdgeS000G034082F02LogY = N3.frac (-2131680669) (15048188515) := rfl
  have hInt4 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2131680669 : Int) * (-2131680669 : Int) * (226447977582977905225 : Int) = (4544062474588287561 : Int) * 15048188515 * 15048188515 := rfl
  have hBridge8 : (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) = N3.frac (4544062474588287561) (226447977582977905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F02LogY ^ 2) = (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) := pow_two q11EdgeS000G034082F02LogY
  have hBridge10 : (q11EdgeS000G034082F02LogY ^ 2) = N3.frac (4544062474588287561) (226447977582977905225) := hBridge9.trans hBridge8
  have hInt11 : (51278686551420863887661197630529082300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11611954862680702371389947941419078845803614993684986208265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20648503772961431536068254082427328721 : Int) * (4544062474588287561 : Int) * (11611954862680702371389947941419078845803614993684986208265625 : Int) = (93828091151108714815262709184077403996837981927022339481 : Int) * 51278686551420863887661197630529082300625 * 226447977582977905225 := rfl
  have hBridge15 : (q11EdgeS000G034082F02LogP2 * (q11EdgeS000G034082F02LogY ^ 2)) = N3.frac (93828091151108714815262709184077403996837981927022339481) (11611954862680702371389947941419078845803614993684986208265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11611954862680702371389947941419078845803614993684986208265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11611954862680702371389947941419078845803614993684986208265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93828091151108714815262709184077403996837981927022339481 : Int) * 11611954862680702371389947941419078845803614993684986208265625 = (93828091151108714815262709184077403996837981927022339481 : Int) * 11611954862680702371389947941419078845803614993684986208265625 := rfl
  have hBridge19 : (q11EdgeS000G034082F02LogP2 * (q11EdgeS000G034082F02LogY ^ 2)) = q11EdgeS000G034082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F02LogY ^ 2) 2 q11EdgeS000G034082F02LogP2 q11EdgeS000G034082F02LogP3 q11EdgeS000G034082F02LogP2_exact hBridge19
theorem q11EdgeS000G034082F02LogP4_exact : (q11EdgeS000G034082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G034082F02LogP4 := by
  have hBridge1 : q11EdgeS000G034082F02LogP4 = N3.frac (426360708062002473382974547539456754573522284364983887495310788079791495841) (2629503694438870970353204785974266736346019153982535152885526323118334642875390625) := rfl
  have hBridge2 : q11EdgeS000G034082F02LogP3 = N3.frac (93828091151108714815262709184077403996837981927022339481) (11611954862680702371389947941419078845803614993684986208265625) := rfl
  have hBridge3 : q11EdgeS000G034082F02LogY = N3.frac (-2131680669) (15048188515) := rfl
  have hInt4 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2131680669 : Int) * (-2131680669 : Int) * (226447977582977905225 : Int) = (4544062474588287561 : Int) * 15048188515 * 15048188515 := rfl
  have hBridge8 : (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) = N3.frac (4544062474588287561) (226447977582977905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F02LogY ^ 2) = (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) := pow_two q11EdgeS000G034082F02LogY
  have hBridge10 : (q11EdgeS000G034082F02LogY ^ 2) = N3.frac (4544062474588287561) (226447977582977905225) := hBridge9.trans hBridge8
  have hInt11 : (11611954862680702371389947941419078845803614993684986208265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2629503694438870970353204785974266736346019153982535152885526323118334642875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93828091151108714815262709184077403996837981927022339481 : Int) * (4544062474588287561 : Int) * (2629503694438870970353204785974266736346019153982535152885526323118334642875390625 : Int) = (426360708062002473382974547539456754573522284364983887495310788079791495841 : Int) * 11611954862680702371389947941419078845803614993684986208265625 * 226447977582977905225 := rfl
  have hBridge15 : (q11EdgeS000G034082F02LogP3 * (q11EdgeS000G034082F02LogY ^ 2)) = N3.frac (426360708062002473382974547539456754573522284364983887495310788079791495841) (2629503694438870970353204785974266736346019153982535152885526323118334642875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2629503694438870970353204785974266736346019153982535152885526323118334642875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2629503694438870970353204785974266736346019153982535152885526323118334642875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (426360708062002473382974547539456754573522284364983887495310788079791495841 : Int) * 2629503694438870970353204785974266736346019153982535152885526323118334642875390625 = (426360708062002473382974547539456754573522284364983887495310788079791495841 : Int) * 2629503694438870970353204785974266736346019153982535152885526323118334642875390625 := rfl
  have hBridge19 : (q11EdgeS000G034082F02LogP3 * (q11EdgeS000G034082F02LogY ^ 2)) = q11EdgeS000G034082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F02LogY ^ 2) 3 q11EdgeS000G034082F02LogP3 q11EdgeS000G034082F02LogP4 q11EdgeS000G034082F02LogP3_exact hBridge19
theorem q11EdgeS000G034082F02LogP5_exact : (q11EdgeS000G034082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G034082F02LogP5 := by
  have hBridge1 : q11EdgeS000G034082F02LogP5 = N3.frac (1937409694143437405646786943813611988300436051798713222630304408059661836451863583110843533801) (595445793652651036965881679361165080996670892132996195858778208114524461561272890010059322266103515625) := rfl
  have hBridge2 : q11EdgeS000G034082F02LogP4 = N3.frac (426360708062002473382974547539456754573522284364983887495310788079791495841) (2629503694438870970353204785974266736346019153982535152885526323118334642875390625) := rfl
  have hBridge3 : q11EdgeS000G034082F02LogY = N3.frac (-2131680669) (15048188515) := rfl
  have hInt4 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2131680669 : Int) * (-2131680669 : Int) * (226447977582977905225 : Int) = (4544062474588287561 : Int) * 15048188515 * 15048188515 := rfl
  have hBridge8 : (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) = N3.frac (4544062474588287561) (226447977582977905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F02LogY ^ 2) = (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) := pow_two q11EdgeS000G034082F02LogY
  have hBridge10 : (q11EdgeS000G034082F02LogY ^ 2) = N3.frac (4544062474588287561) (226447977582977905225) := hBridge9.trans hBridge8
  have hInt11 : (2629503694438870970353204785974266736346019153982535152885526323118334642875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595445793652651036965881679361165080996670892132996195858778208114524461561272890010059322266103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (426360708062002473382974547539456754573522284364983887495310788079791495841 : Int) * (4544062474588287561 : Int) * (595445793652651036965881679361165080996670892132996195858778208114524461561272890010059322266103515625 : Int) = (1937409694143437405646786943813611988300436051798713222630304408059661836451863583110843533801 : Int) * 2629503694438870970353204785974266736346019153982535152885526323118334642875390625 * 226447977582977905225 := rfl
  have hBridge15 : (q11EdgeS000G034082F02LogP4 * (q11EdgeS000G034082F02LogY ^ 2)) = N3.frac (1937409694143437405646786943813611988300436051798713222630304408059661836451863583110843533801) (595445793652651036965881679361165080996670892132996195858778208114524461561272890010059322266103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595445793652651036965881679361165080996670892132996195858778208114524461561272890010059322266103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595445793652651036965881679361165080996670892132996195858778208114524461561272890010059322266103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1937409694143437405646786943813611988300436051798713222630304408059661836451863583110843533801 : Int) * 595445793652651036965881679361165080996670892132996195858778208114524461561272890010059322266103515625 = (1937409694143437405646786943813611988300436051798713222630304408059661836451863583110843533801 : Int) * 595445793652651036965881679361165080996670892132996195858778208114524461561272890010059322266103515625 := rfl
  have hBridge19 : (q11EdgeS000G034082F02LogP4 * (q11EdgeS000G034082F02LogY ^ 2)) = q11EdgeS000G034082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F02LogY ^ 2) 4 q11EdgeS000G034082F02LogP4 q11EdgeS000G034082F02LogP5 q11EdgeS000G034082F02LogP4_exact hBridge19
theorem q11EdgeS000G034082F02LogP6_exact : (q11EdgeS000G034082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G034082F02LogP6 := by
  have hBridge1 : q11EdgeS000G034082F02LogP6 = N3.frac (8803710689060765511992879025580696605095292336012877016591108500540324289055805819632212005643673618826411349361) (134837495732934009466536227110992226183914402393158855395342157283863388332049074985733345579796409658545368187070556640625) := rfl
  have hBridge2 : q11EdgeS000G034082F02LogP5 = N3.frac (1937409694143437405646786943813611988300436051798713222630304408059661836451863583110843533801) (595445793652651036965881679361165080996670892132996195858778208114524461561272890010059322266103515625) := rfl
  have hBridge3 : q11EdgeS000G034082F02LogY = N3.frac (-2131680669) (15048188515) := rfl
  have hInt4 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2131680669 : Int) * (-2131680669 : Int) * (226447977582977905225 : Int) = (4544062474588287561 : Int) * 15048188515 * 15048188515 := rfl
  have hBridge8 : (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) = N3.frac (4544062474588287561) (226447977582977905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F02LogY ^ 2) = (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) := pow_two q11EdgeS000G034082F02LogY
  have hBridge10 : (q11EdgeS000G034082F02LogY ^ 2) = N3.frac (4544062474588287561) (226447977582977905225) := hBridge9.trans hBridge8
  have hInt11 : (595445793652651036965881679361165080996670892132996195858778208114524461561272890010059322266103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (134837495732934009466536227110992226183914402393158855395342157283863388332049074985733345579796409658545368187070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1937409694143437405646786943813611988300436051798713222630304408059661836451863583110843533801 : Int) * (4544062474588287561 : Int) * (134837495732934009466536227110992226183914402393158855395342157283863388332049074985733345579796409658545368187070556640625 : Int) = (8803710689060765511992879025580696605095292336012877016591108500540324289055805819632212005643673618826411349361 : Int) * 595445793652651036965881679361165080996670892132996195858778208114524461561272890010059322266103515625 * 226447977582977905225 := rfl
  have hBridge15 : (q11EdgeS000G034082F02LogP5 * (q11EdgeS000G034082F02LogY ^ 2)) = N3.frac (8803710689060765511992879025580696605095292336012877016591108500540324289055805819632212005643673618826411349361) (134837495732934009466536227110992226183914402393158855395342157283863388332049074985733345579796409658545368187070556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (134837495732934009466536227110992226183914402393158855395342157283863388332049074985733345579796409658545368187070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (134837495732934009466536227110992226183914402393158855395342157283863388332049074985733345579796409658545368187070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8803710689060765511992879025580696605095292336012877016591108500540324289055805819632212005643673618826411349361 : Int) * 134837495732934009466536227110992226183914402393158855395342157283863388332049074985733345579796409658545368187070556640625 = (8803710689060765511992879025580696605095292336012877016591108500540324289055805819632212005643673618826411349361 : Int) * 134837495732934009466536227110992226183914402393158855395342157283863388332049074985733345579796409658545368187070556640625 := rfl
  have hBridge19 : (q11EdgeS000G034082F02LogP5 * (q11EdgeS000G034082F02LogY ^ 2)) = q11EdgeS000G034082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F02LogY ^ 2) 5 q11EdgeS000G034082F02LogP5 q11EdgeS000G034082F02LogP6 q11EdgeS000G034082F02LogP5_exact hBridge19
def q11EdgeS000G034082F02LogPositive : QI := ⟨((3497000879447 : Rat) / 1099511627776), ((3497000879491 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G034082F02LogPositive_exact : logPos q11EdgeS000G034082F02LogArgument q11EdgeS000G034082F02LogK = q11EdgeS000G034082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G034082F02LogArgument q11EdgeS000G034082F02LogK q11EdgeS000G034082F02LogDown q11EdgeS000G034082F02LogUp q11EdgeS000G034082F02LogY q11EdgeS000G034082F02LogH0 q11EdgeS000G034082F02LogP6 q11EdgeS000G034082F02LogPositive
    q11EdgeS000G034082F02LogDown_exact q11EdgeS000G034082F02LogUp_exact q11EdgeS000G034082F02LogY_exact q11EdgeS000G034082F02LogH0_exact q11EdgeS000G034082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F02LogDown = N3.frac (6458253923) (8589934592) := rfl
  have hBridge5 : q11EdgeS000G034082F02LogUp = N3.frac (826656502145) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082F02LogY = N3.frac (-2131680669) (15048188515) := rfl
  have hBridge7 : q11EdgeS000G034082F02LogH0 = N3.frac (46159753805567746995151072018971425036765277158380901734421678930606147976576646898030596923504381505532) (45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125) := rfl
  have hBridge8 : q11EdgeS000G034082F02LogP6 = N3.frac (8803710689060765511992879025580696605095292336012877016591108500540324289055805819632212005643673618826411349361) (134837495732934009466536227110992226183914402393158855395342157283863388332049074985733345579796409658545368187070556640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt11 : (0 : Int) * 8589934592 < (6458253923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6458253922 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G034082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (15048188515 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15048188514 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-2131680669 : Int) * 1 < (0 : Int) * 15048188515 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2131680668 rfl
  have hBridge16 : q11EdgeS000G034082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G034082F02LogY) = N3.frac (2131680669) (15048188515) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-2131680669) (15048188515))
  have hInt18 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (689949302607864009000507227334292961983232370761752904943678273082657544150773736761727935440096627717452099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-2131680669 : Int) * (46159753805567746995151072018971425036765277158380901734421678930606147976576646898030596923504381505532 : Int) * (689949302607864009000507227334292961983232370761752904943678273082657544150773736761727935440096627717452099609375 : Int) = (-98397854873127950839446376957468188014255155608947819566055264870897718094221902989370637632365161792143680960908 : Int) * 15048188515 * 45849326111254129846372889310809711236743658694240707081125922024818383540218012530774567814489970703125 := rfl
  have hBridge22 : (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogH0) = N3.frac (-98397854873127950839446376957468188014255155608947819566055264870897718094221902989370637632365161792143680960908) (689949302607864009000507227334292961983232370761752904943678273082657544150773736761727935440096627717452099609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (689949302607864009000507227334292961983232370761752904943678273082657544150773736761727935440096627717452099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (689949302607864009000507227334292961983232370761752904943678273082657544150773736761727935440096627717452099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-98397854873127950839446376957468188014255155608947819566055264870897718094221902989370637632365161792143680960908 : Int) * (689949302607864009000507227334292961983232370761752904943678273082657544150773736761727935440096627717452099609375 : Int) = (-196795709746255901678892753914936376028510311217895639132110529741795436188443805978741275264730323584287361921816 : Int) * 1 * 689949302607864009000507227334292961983232370761752904943678273082657544150773736761727935440096627717452099609375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogH0)) = N3.frac (-196795709746255901678892753914936376028510311217895639132110529741795436188443805978741275264730323584287361921816) (689949302607864009000507227334292961983232370761752904943678273082657544150773736761727935440096627717452099609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (134837495732934009466536227110992226183914402393158855395342157283863388332049074985733345579796409658545368187070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2029060054679699068507231729643064848315062987835821602330733635734356635127325896616686319806418347861957481159121521934110107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2131680669 : Int) * (8803710689060765511992879025580696605095292336012877016591108500540324289055805819632212005643673618826411349361 : Int) * (2029060054679699068507231729643064848315062987835821602330733635734356635127325896616686319806418347861957481159121521934110107421875 : Int) = (18766699891339503608257107884485927452635561575582502471341658267883385341971429527927687022140337955397535540075049202509 : Int) * 15048188515 * 134837495732934009466536227110992226183914402393158855395342157283863388332049074985733345579796409658545368187070556640625 := rfl
  have hBridge32 : ((-q11EdgeS000G034082F02LogY) * q11EdgeS000G034082F02LogP6) = N3.frac (18766699891339503608257107884485927452635561575582502471341658267883385341971429527927687022140337955397535540075049202509) (2029060054679699068507231729643064848315062987835821602330733635734356635127325896616686319806418347861957481159121521934110107421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (15048188515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-2131680669 : Int) * (-2131680669 : Int) * (226447977582977905225 : Int) = (4544062474588287561 : Int) * 15048188515 * 15048188515 := rfl
  have hBridge37 : (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) = N3.frac (4544062474588287561) (226447977582977905225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G034082F02LogY ^ 2) = (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogY) := pow_two q11EdgeS000G034082F02LogY
  have hBridge39 : (q11EdgeS000G034082F02LogY ^ 2) = N3.frac (4544062474588287561) (226447977582977905225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 226447977582977905225 - (4544062474588287561 : Int) * 1) * (226447977582977905225 : Int) = (221903915108389617664 : Int) * 1 * 226447977582977905225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G034082F02LogY ^ 2)) = N3.frac (221903915108389617664) (226447977582977905225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2029060054679699068507231729643064848315062987835821602330733635734356635127325896616686319806418347861957481159121521934110107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (226447977582977905225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1988343525649195772753475438786309807452703525868742152147529261022953910709026965534472934238973533235588101062346250649600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (221903915108389617664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (18766699891339503608257107884485927452635561575582502471341658267883385341971429527927687022140337955397535540075049202509 : Int) * 226447977582977905225 * (1988343525649195772753475438786309807452703525868742152147529261022953910709026965534472934238973533235588101062346250649600000000000 : Int) = (18766699891339503608257107884485927452635561575582502471341658267883385341971429527927687022140337955397535540075049202509 : Int) * 2029060054679699068507231729643064848315062987835821602330733635734356635127325896616686319806418347861957481159121521934110107421875 * (221903915108389617664 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G034082F02LogY) * q11EdgeS000G034082F02LogP6) / ((1 : Rat) - (q11EdgeS000G034082F02LogY ^ 2))) = N3.frac (18766699891339503608257107884485927452635561575582502471341658267883385341971429527927687022140337955397535540075049202509) (1988343525649195772753475438786309807452703525868742152147529261022953910709026965534472934238973533235588101062346250649600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1988343525649195772753475438786309807452703525868742152147529261022953910709026965534472934238973533235588101062346250649600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (994171762824597886376737719393154903726351762934371076073764630511476955354513482767236467119486766617794050531173125324800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (18766699891339503608257107884485927452635561575582502471341658267883385341971429527927687022140337955397535540075049202509 : Int) * (994171762824597886376737719393154903726351762934371076073764630511476955354513482767236467119486766617794050531173125324800000000000 : Int) = (18766699891339503608257107884485927452635561575582502471341658267883385341971429527927687022140337955397535540075049202509 : Int) * 1 * 1988343525649195772753475438786309807452703525868742152147529261022953910709026965534472934238973533235588101062346250649600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G034082F02LogY) * q11EdgeS000G034082F02LogP6) / ((1 : Rat) - (q11EdgeS000G034082F02LogY ^ 2)))) = N3.frac (18766699891339503608257107884485927452635561575582502471341658267883385341971429527927687022140337955397535540075049202509) (994171762824597886376737719393154903726351762934371076073764630511476955354513482767236467119486766617794050531173125324800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G034082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G034082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G034082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G034082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826656502145 : Int) * 8589934592 - (6458253923 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge71 : (q11EdgeS000G034082F02LogUp - q11EdgeS000G034082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826656502144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6458253923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 8589934592 * (826656502144 : Int) = (1 : Int) * 1099511627776 * (6458253923 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G034082F02LogUp - q11EdgeS000G034082F02LogDown) / q11EdgeS000G034082F02LogDown) = N3.frac (1) (826656502144) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (689949302607864009000507227334292961983232370761752904943678273082657544150773736761727935440096627717452099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (994171762824597886376737719393154903726351762934371076073764630511476955354513482767236467119486766617794050531173125324800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1391840467954437040927432807150416865216892468108119506503270482716067737496318875874131053967281473264911670743642375454720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-196795709746255901678892753914936376028510311217895639132110529741795436188443805978741275264730323584287361921816 : Int) * 994171762824597886376737719393154903726351762934371076073764630511476955354513482767236467119486766617794050531173125324800000000000 - (18766699891339503608257107884485927452635561575582502471341658267883385341971429527927687022140337955397535540075049202509 : Int) * 689949302607864009000507227334292961983232370761752904943678273082657544150773736761727935440096627717452099609375) * (1391840467954437040927432807150416865216892468108119506503270482716067737496318875874131053967281473264911670743642375454720000000000 : Int) = (-396997622473804769954362310481875588423176504376739129671559933301793989970037341965565722598381346926361002708836581994767146161311 : Int) * 689949302607864009000507227334292961983232370761752904943678273082657544150773736761727935440096627717452099609375 * 994171762824597886376737719393154903726351762934371076073764630511476955354513482767236467119486766617794050531173125324800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082F02LogY) * q11EdgeS000G034082F02LogP6) / ((1 : Rat) - (q11EdgeS000G034082F02LogY ^ 2))))) = N3.frac (-396997622473804769954362310481875588423176504376739129671559933301793989970037341965565722598381346926361002708836581994767146161311) (1391840467954437040927432807150416865216892468108119506503270482716067737496318875874131053967281473264911670743642375454720000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G034082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1391840467954437040927432807150416865216892468108119506503270482716067737496318875874131053967281473264911670743642375454720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13592192069867549227806961007328289699383715508868354555696000807774098998987489022208311073899233137352653034605882572800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-396997622473804769954362310481875588423176504376739129671559933301793989970037341965565722598381346926361002708836581994767146161311 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1391840467954437040927432807150416865216892468108119506503270482716067737496318875874131053967281473264911670743642375454720000000000) * (13592192069867549227806961007328289699383715508868354555696000807774098998987489022208311073899233137352653034605882572800000000000000000000 : Int) = (43230018147318944868328686267557491411533733565011874168527314008325655718136607452622960758691925070032444674068822156235850237642767405913 : Int) * 1391840467954437040927432807150416865216892468108119506503270482716067737496318875874131053967281473264911670743642375454720000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082F02LogY) * q11EdgeS000G034082F02LogP6) / ((1 : Rat) - (q11EdgeS000G034082F02LogY ^ 2))))) + ((q11EdgeS000G034082F02LogK : Rat) * L2.lo)) = N3.frac (43230018147318944868328686267557491411533733565011874168527314008325655718136607452622960758691925070032444674068822156235850237642767405913) (13592192069867549227806961007328289699383715508868354555696000807774098998987489022208311073899233137352653034605882572800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (689949302607864009000507227334292961983232370761752904943678273082657544150773736761727935440096627717452099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (994171762824597886376737719393154903726351762934371076073764630511476955354513482767236467119486766617794050531173125324800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6959202339772185204637164035752084326084462340540597532516352413580338687481594379370655269836407366324558353718211877273600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-196795709746255901678892753914936376028510311217895639132110529741795436188443805978741275264730323584287361921816 : Int) * 994171762824597886376737719393154903726351762934371076073764630511476955354513482767236467119486766617794050531173125324800000000000 + (18766699891339503608257107884485927452635561575582502471341658267883385341971429527927687022140337955397535540075049202509 : Int) * 689949302607864009000507227334292961983232370761752904943678273082657544150773736761727935440096627717452099609375) * (6959202339772185204637164035752084326084462340540597532516352413580338687481594379370655269836407366324558353718211877273600000000000 : Int) = (-1984988112106290051293058501893778431733079537546797786299644631910186734099819315040228599600919116321840282168617412412785041971429 : Int) * 689949302607864009000507227334292961983232370761752904943678273082657544150773736761727935440096627717452099609375 * 994171762824597886376737719393154903726351762934371076073764630511476955354513482767236467119486766617794050531173125324800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082F02LogY) * q11EdgeS000G034082F02LogP6) / ((1 : Rat) - (q11EdgeS000G034082F02LogY ^ 2))))) = N3.frac (-1984988112106290051293058501893778431733079537546797786299644631910186734099819315040228599600919116321840282168617412412785041971429) (6959202339772185204637164035752084326084462340540597532516352413580338687481594379370655269836407366324558353718211877273600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6959202339772185204637164035752084326084462340540597532516352413580338687481594379370655269836407366324558353718211877273600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826656502144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6959202339772185204637164035752084326084462340540597532516352413580338687481594379370655269836407366324558353718211877273600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1984988112106290051293058501893778431733079537546797786299644631910186734099819315040228599600919116321840282168617412412785041971429 : Int) * 826656502144 + (1 : Int) * 6959202339772185204637164035752084326084462340540597532516352413580338687481594379370655269836407366324558353718211877273600000000000) * (6959202339772185204637164035752084326084462340540597532516352413580338687481594379370655269836407366324558353718211877273600000000000 : Int) = (-1984988112097871557853857412600958465287589692288272347854217713346646691756535873969503459565443734426485695852917571798385041971429 : Int) * 6959202339772185204637164035752084326084462340540597532516352413580338687481594379370655269836407366324558353718211877273600000000000 * 826656502144 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082F02LogY) * q11EdgeS000G034082F02LogP6) / ((1 : Rat) - (q11EdgeS000G034082F02LogY ^ 2))))) + ((q11EdgeS000G034082F02LogUp - q11EdgeS000G034082F02LogDown) / q11EdgeS000G034082F02LogDown)) = N3.frac (-1984988112097871557853857412600958465287589692288272347854217713346646691756535873969503459565443734426485695852917571798385041971429) (6959202339772185204637164035752084326084462340540597532516352413580338687481594379370655269836407366324558353718211877273600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G034082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6959202339772185204637164035752084326084462340540597532516352413580338687481594379370655269836407366324558353718211877273600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13592192069867549227806961007328289699383715508868354555696000807774098998987489022208311073899233137352653034605882572800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1984988112097871557853857412600958465287589692288272347854217713346646691756535873969503459565443734426485695852917571798385041971429 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 6959202339772185204637164035752084326084462340540597532516352413580338687481594379370655269836407366324558353718211877273600000000000) * (13592192069867549227806961007328289699383715508868354555696000807774098998987489022208311073899233137352653034605882572800000000000000000000 : Int) = (43230018147848539188548901407220148448353027802852076750820291088140160104379249245447622568972923062419500521804070935546540629446902287527 : Int) * 6959202339772185204637164035752084326084462340540597532516352413580338687481594379370655269836407366324558353718211877273600000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082F02LogY) * q11EdgeS000G034082F02LogP6) / ((1 : Rat) - (q11EdgeS000G034082F02LogY ^ 2))))) + ((q11EdgeS000G034082F02LogUp - q11EdgeS000G034082F02LogDown) / q11EdgeS000G034082F02LogDown)) + ((q11EdgeS000G034082F02LogK : Rat) * L2.hi)) = N3.frac (43230018147848539188548901407220148448353027802852076750820291088140160104379249245447622568972923062419500521804070935546540629446902287527) (13592192069867549227806961007328289699383715508868354555696000807774098998987489022208311073899233137352653034605882572800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13592192069867549227806961007328289699383715508868354555696000807774098998987489022208311073899233137352653034605882572800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497000879447 : Int) * 13592192069867549227806961007328289699383715508868354555696000807774098998987489022208311073899233137352653034605882572800000000000000000000 ≤ (43230018147318944868328686267557491411533733565011874168527314008325655718136607452622960758691925070032444674068822156235850237642767405913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5313923971367436862289150971350904377804278789229806044382340983652032555082445123763185477283433322647743932722882516355619668759557439488 rfl
  have hInt115 : (43230018147318944868328686267557491411533733565011874168527314008325655718136607452622960758691925070032444674068822156235850237642767405913 : Int) * 1099511627776 < ((3497000879447 : Int)+1) * 13592192069867549227806961007328289699383715508868354555696000807774098998987489022208311073899233137352653034605882572800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8278268098500112365517810035977385321579436719638548511313659824122066443905043898445125596615799814704909101883000056444380331240442560511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082F02LogY) * q11EdgeS000G034082F02LogP6) / ((1 : Rat) - (q11EdgeS000G034082F02LogY ^ 2))))) + ((q11EdgeS000G034082F02LogK : Rat) * L2.lo))) = N3.frac (3497000879447) 1099511627776 := root129_rdn_cert (3497000879447 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13592192069867549227806961007328289699383715508868354555696000807774098998987489022208311073899233137352653034605882572800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497000879491 : Int)-1) * 13592192069867549227806961007328289699383715508868354555696000807774098998987489022208311073899233137352653034605882572800000000000000000000 < (43230018147848539188548901407220148448353027802852076750820291088140160104379249245447622568972923062419500521804070935546540629446902287527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3144778053315759057997045730637420315482947738440383709359096101704673729751281147568803870896239392086651876884115816883172719629751549951 rfl
  have hInt119 : (43230018147848539188548901407220148448353027802852076750820291088140160104379249245447622568972923062419500521804070935546540629446902287527 : Int) * 1099511627776 ≤ (3497000879491 : Int) * 13592192069867549227806961007328289699383715508868354555696000807774098998987489022208311073899233137352653034605882572800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10447414016551790169809915276690869383900767770427970846336904706069425269236207874639507203002993745266001157721766755916827280370248450048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082F02LogY) * q11EdgeS000G034082F02LogP6) / ((1 : Rat) - (q11EdgeS000G034082F02LogY ^ 2))))) + ((q11EdgeS000G034082F02LogUp - q11EdgeS000G034082F02LogDown) / q11EdgeS000G034082F02LogDown)) + ((q11EdgeS000G034082F02LogK : Rat) * L2.hi))) = N3.frac (3497000879491) 1099511627776 := root129_rup_cert (3497000879491 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G034082F02LogPositive.lo = N3.frac (3497000879447) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G034082F02LogPositive.hi = N3.frac (3497000879491) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497000879447 : Int) * 1099511627776 = (3497000879447 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082F02LogY) * q11EdgeS000G034082F02LogP6) / ((1 : Rat) - (q11EdgeS000G034082F02LogY ^ 2))))) + ((q11EdgeS000G034082F02LogK : Rat) * L2.lo))) = q11EdgeS000G034082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497000879491 : Int) * 1099511627776 = (3497000879491 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G034082F02LogY * q11EdgeS000G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082F02LogY) * q11EdgeS000G034082F02LogP6) / ((1 : Rat) - (q11EdgeS000G034082F02LogY ^ 2))))) + ((q11EdgeS000G034082F02LogUp - q11EdgeS000G034082F02LogDown) / q11EdgeS000G034082F02LogDown)) + ((q11EdgeS000G034082F02LogK : Rat) * L2.hi))) = q11EdgeS000G034082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G034082F02LogValue : QI := ⟨((3497000879447 : Rat) / 1099511627776), ((3497000879491 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G034082F02LogValue_exact : logI q11EdgeS000G034082F02LogArgument = q11EdgeS000G034082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G034082F02LogArgument q11EdgeS000G034082F02LogK q11EdgeS000G034082F02LogPositive q11EdgeS000G034082F02LogValue q11EdgeS000G034082F02LogK_exact q11EdgeS000G034082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F02LogArgument = N3.frac (37644671797487391072881099012913120345522041) (1564689893027194140345171817223076025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564689893027194140345171817223076025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564689893027194140345171817223076024999999 rfl
  have hInt7 : (0 : Int) * 1564689893027194140345171817223076025000000 < (37644671797487391072881099012913120345522041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37644671797487391072881099012913120345522040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G034082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082F02LogPositive.lo = N3.frac (3497000879447) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G034082F02LogPositive.hi = N3.frac (3497000879491) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G034082F02LogValue.lo = N3.frac (3497000879447) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G034082F02LogValue.hi = N3.frac (3497000879491) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3497000879447 : Int) * 1099511627776 = (3497000879447 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G034082F02LogPositive.lo = q11EdgeS000G034082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497000879491 : Int) * 1099511627776 = (3497000879491 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G034082F02LogPositive.hi = q11EdgeS000G034082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G034082F02AtanMagnitude : Rat := ((6135057603557482344821 : Rat) / 75762777925000000000)
def q11EdgeS000G034082F02AtanReduced : Rat := ((75762777925000000000 : Rat) / 6135057603557482344821)
def q11EdgeS000G034082F02AtanRatio : Rat := ((75762777925000000000 : Rat) / 6135057603557482344821)
def q11EdgeS000G034082F02AtanDown : Rat := ((13578039631 : Rat) / 1099511627776)
def q11EdgeS000G034082F02AtanUp : Rat := ((848627477 : Rat) / 68719476736)
def q11EdgeS000G034082F02AtanIndex : Nat := 0
theorem q11EdgeS000G034082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G034082F02AtanArgument = q11EdgeS000G034082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G034082F02AtanArgument = N3.frac (6135057603557482344821) (75762777925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (0 : Int) * 75762777925000000000 ≤ (6135057603557482344821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6135057603557482344821 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G034082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G034082F02AtanMagnitude = N3.frac (6135057603557482344821) (75762777925000000000) := rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6135057603557482344821 : Int) * 75762777925000000000 = (6135057603557482344821 : Int) * 75762777925000000000 := rfl
  have hBridge11 : q11EdgeS000G034082F02AtanArgument = q11EdgeS000G034082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G034082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G034082F02AtanMagnitude = q11EdgeS000G034082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G034082F02AtanMagnitude = N3.frac (6135057603557482344821) (75762777925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (1 : Int) * 75762777925000000000 < (6135057603557482344821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6059294825632482344820 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G034082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6135057603557482344821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6135057603557482344821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 75762777925000000000 * (6135057603557482344821 : Int) = (75762777925000000000 : Int) * 1 * (6135057603557482344821 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G034082F02AtanMagnitude) = N3.frac (75762777925000000000) (6135057603557482344821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G034082F02AtanReduced = N3.frac (75762777925000000000) (6135057603557482344821) := rfl
  have hInt14 : (6135057603557482344821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6135057603557482344821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (75762777925000000000 : Int) * 6135057603557482344821 = (75762777925000000000 : Int) * 6135057603557482344821 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G034082F02AtanMagnitude) = q11EdgeS000G034082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G034082F02AtanIndex_exact : atIdx q11EdgeS000G034082F02AtanReduced = q11EdgeS000G034082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G034082F02AtanReduced = N3.frac (75762777925000000000) (6135057603557482344821) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6135057603557482344821 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6135057603557482344820 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (75762777925000000000 : Int) * 8 < (1 : Int) * 6135057603557482344821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5528955380157482344820 rfl
  have hBridge13 : q11EdgeS000G034082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G034082F02AtanIndex]
theorem q11EdgeS000G034082F02AtanRatio_exact : (q11EdgeS000G034082F02AtanReduced - (q11EdgeS000G034082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G034082F02AtanReduced * ((q11EdgeS000G034082F02AtanIndex : Rat) / 4)) = q11EdgeS000G034082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G034082F02AtanReduced = N3.frac (75762777925000000000) (6135057603557482344821) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G034082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G034082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G034082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G034082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6135057603557482344821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6135057603557482344821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((75762777925000000000 : Int) * 1 - (0 : Int) * 6135057603557482344821) * (6135057603557482344821 : Int) = (75762777925000000000 : Int) * 6135057603557482344821 * 1 := rfl
  have hBridge16 : (q11EdgeS000G034082F02AtanReduced - ((q11EdgeS000G034082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (75762777925000000000) (6135057603557482344821) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6135057603557482344821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75762777925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6135057603557482344821 * 1 := rfl
  have hBridge22 : (q11EdgeS000G034082F02AtanReduced * ((q11EdgeS000G034082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G034082F02AtanReduced * ((q11EdgeS000G034082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6135057603557482344821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6135057603557482344821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (75762777925000000000 : Int) * 1 * (6135057603557482344821 : Int) = (75762777925000000000 : Int) * 6135057603557482344821 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082F02AtanReduced - ((q11EdgeS000G034082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082F02AtanReduced * ((q11EdgeS000G034082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (75762777925000000000) (6135057603557482344821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G034082F02AtanRatio = N3.frac (75762777925000000000) (6135057603557482344821) := rfl
  have hInt35 : (6135057603557482344821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6135057603557482344821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (75762777925000000000 : Int) * 6135057603557482344821 = (75762777925000000000 : Int) * 6135057603557482344821 := rfl
  have hBridge38 : ((q11EdgeS000G034082F02AtanReduced - ((q11EdgeS000G034082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082F02AtanReduced * ((q11EdgeS000G034082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G034082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G034082F02AtanDown_exact : rdn q11EdgeS000G034082F02AtanRatio = q11EdgeS000G034082F02AtanDown := by
  have hBridge1 : q11EdgeS000G034082F02AtanRatio = N3.frac (75762777925000000000) (6135057603557482344821) := rfl
  have hInt2 : 0 < (6135057603557482344821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13578039631 : Int) * 6135057603557482344821 ≤ (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1576967780237654398949 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 < ((13578039631 : Int)+1) * 6135057603557482344821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4558089823319827945871 rfl
  have hBridge5 : (rdn q11EdgeS000G034082F02AtanRatio) = N3.frac (13578039631) 1099511627776 := root129_rdn_cert (13578039631 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082F02AtanDown = N3.frac (13578039631) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13578039631 : Int) * 1099511627776 = (13578039631 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G034082F02AtanRatio) = q11EdgeS000G034082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G034082F02AtanUp_exact : rup q11EdgeS000G034082F02AtanRatio = q11EdgeS000G034082F02AtanUp := by
  have hBridge1 : q11EdgeS000G034082F02AtanRatio = N3.frac (75762777925000000000) (6135057603557482344821) := rfl
  have hInt2 : 0 < (6135057603557482344821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13578039632 : Int)-1) * 6135057603557482344821 < (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576967780237654398948 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 ≤ (13578039632 : Int) * 6135057603557482344821 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4558089823319827945872 rfl
  have hBridge5 : (rup q11EdgeS000G034082F02AtanRatio) = N3.frac (13578039632) 1099511627776 := root129_rup_cert (13578039632 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082F02AtanUp = N3.frac (848627477) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13578039632 : Int) * 68719476736 = (848627477 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G034082F02AtanRatio) = q11EdgeS000G034082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G034082F02AtanH0 : Rat := ((8947041033279781808241150076871988851160576726659641759986179244968778597112638335238368936463714276962896447671022369906213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G034082F02AtanH1 : Rat := ((2466839312210026708185016492101182768903422489810687292247648307894249237096492954611761652513368507 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G034082F02AtanH2 : Rat := ((1224291655414565606687672018011348028564596305224412739302681485676638945893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G034082F02AtanH3 : Rat := ((144671502370502781123935448613811907479091779067775 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G034082F02AtanH4 : Rat := ((13296524747318931862222487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G034082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082F02AtanP1 : Rat := ((184363160221006616161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G034082F02AtanP2 : Rat := ((33989774846676556321541981906935586377921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G034082F02AtanP3 : Rat := ((6266462305933770544295714166497797512039789752736646732181281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G034082F02AtanP4 : Rat := ((1155304794127766317796157617562911031232342464945425429390823841665403336236282241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G034082F02AtanP5 : Rat := ((212995642863874445275222231621449526542235861588886853665943394138999834573576734727462411638347896801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G034082F02AtanP6 : Rat := ((39268549831688788860568778624220198241766009074804903841215148975999616167893332836881679515658599588097983936480246800961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G034082F02AtanH6_exact : hsum (-q11EdgeS000G034082F02AtanDown ^ 2) 6 0 = q11EdgeS000G034082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G034082F02AtanDown = N3.frac (13578039631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13578039631 : Int) * (13578039631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184363160221006616161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F02AtanDown ^ 2) = (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) := pow_two q11EdgeS000G034082F02AtanDown
  have hBridge8 : (q11EdgeS000G034082F02AtanDown ^ 2) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F02AtanDown ^ 2)) = N3.frac (-184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G034082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G034082F02AtanH5_exact : hsum (-q11EdgeS000G034082F02AtanDown ^ 2) 5 1 = q11EdgeS000G034082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G034082F02AtanDown = N3.frac (13578039631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13578039631 : Int) * (13578039631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184363160221006616161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F02AtanDown ^ 2) = (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) := pow_two q11EdgeS000G034082F02AtanDown
  have hBridge8 : (q11EdgeS000G034082F02AtanDown ^ 2) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F02AtanDown ^ 2)) = N3.frac (-184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-184363160221006616161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH6)) = q11EdgeS000G034082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F02AtanDown ^ 2) 5 0 q11EdgeS000G034082F02AtanH6 q11EdgeS000G034082F02AtanH5 q11EdgeS000G034082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2f6689822f6300fd : q11EdgeS000G034082F02AtanH4 = N3.frac (13296524747318931862222487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G034082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F02AtanH4_exact : hsum (-q11EdgeS000G034082F02AtanDown ^ 2) 4 2 = q11EdgeS000G034082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G034082F02AtanDown = N3.frac (13578039631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13578039631 : Int) * (13578039631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184363160221006616161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F02AtanDown ^ 2) = (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) := pow_two q11EdgeS000G034082F02AtanDown
  have hBridge8 : (q11EdgeS000G034082F02AtanDown ^ 2) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F02AtanDown ^ 2)) = N3.frac (-184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F02AtanH4 = N3.frac (13296524747318931862222487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2f6689822f6300fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-184363160221006616161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-184363160221006616161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH5) = N3.frac (-184363160221006616161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-184363160221006616161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296524747318931862222487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH5)) = N3.frac (13296524747318931862222487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296524747318931862222487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296524747318931862222487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH5)) = q11EdgeS000G034082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F02AtanDown ^ 2) 4 1 q11EdgeS000G034082F02AtanH5 q11EdgeS000G034082F02AtanH4 q11EdgeS000G034082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a1c343c66563a0e6 : q11EdgeS000G034082F02AtanH3 = N3.frac (144671502370502781123935448613811907479091779067775) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G034082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F02AtanH3_exact : hsum (-q11EdgeS000G034082F02AtanDown ^ 2) 3 3 = q11EdgeS000G034082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G034082F02AtanDown = N3.frac (13578039631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13578039631 : Int) * (13578039631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184363160221006616161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F02AtanDown ^ 2) = (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) := pow_two q11EdgeS000G034082F02AtanDown
  have hBridge8 : (q11EdgeS000G034082F02AtanDown ^ 2) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F02AtanDown ^ 2)) = N3.frac (-184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F02AtanH3 = N3.frac (144671502370502781123935448613811907479091779067775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1c343c66563a0e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F02AtanH4 = N3.frac (13296524747318931862222487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2f6689822f6300fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-184363160221006616161 : Int) * (13296524747318931862222487 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2451389322372539747049975014301638120791812407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH4) = N3.frac (-2451389322372539747049975014301638120791812407) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2451389322372539747049975014301638120791812407 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144671502370502781123935448613811907479091779067775 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH4)) = N3.frac (144671502370502781123935448613811907479091779067775) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144671502370502781123935448613811907479091779067775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144671502370502781123935448613811907479091779067775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH4)) = q11EdgeS000G034082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F02AtanDown ^ 2) 3 2 q11EdgeS000G034082F02AtanH4 q11EdgeS000G034082F02AtanH3 q11EdgeS000G034082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e1a2826ec4025b9f : q11EdgeS000G034082F02AtanH2 = N3.frac (1224291655414565606687672018011348028564596305224412739302681485676638945893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G034082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F02AtanH2_exact : hsum (-q11EdgeS000G034082F02AtanDown ^ 2) 2 4 = q11EdgeS000G034082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G034082F02AtanDown = N3.frac (13578039631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13578039631 : Int) * (13578039631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184363160221006616161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F02AtanDown ^ 2) = (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) := pow_two q11EdgeS000G034082F02AtanDown
  have hBridge8 : (q11EdgeS000G034082F02AtanDown ^ 2) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F02AtanDown ^ 2)) = N3.frac (-184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F02AtanH2 = N3.frac (1224291655414565606687672018011348028564596305224412739302681485676638945893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e1a2826ec4025b9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F02AtanH3 = N3.frac (144671502370502781123935448613811907479091779067775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1c343c66563a0e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-184363160221006616161 : Int) * (144671502370502781123935448613811907479091779067775 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-26672095370946742710630000698900580770007062078239735118322363829311775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH3) = N3.frac (-26672095370946742710630000698900580770007062078239735118322363829311775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-26672095370946742710630000698900580770007062078239735118322363829311775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224291655414565606687672018011348028564596305224412739302681485676638945893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH3)) = N3.frac (1224291655414565606687672018011348028564596305224412739302681485676638945893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224291655414565606687672018011348028564596305224412739302681485676638945893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224291655414565606687672018011348028564596305224412739302681485676638945893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH3)) = q11EdgeS000G034082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F02AtanDown ^ 2) 2 3 q11EdgeS000G034082F02AtanH3 q11EdgeS000G034082F02AtanH2 q11EdgeS000G034082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_921ff7a994709cdc : q11EdgeS000G034082F02AtanH1 = N3.frac (2466839312210026708185016492101182768903422489810687292247648307894249237096492954611761652513368507) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G034082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F02AtanH1_exact : hsum (-q11EdgeS000G034082F02AtanDown ^ 2) 1 5 = q11EdgeS000G034082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G034082F02AtanDown = N3.frac (13578039631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13578039631 : Int) * (13578039631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184363160221006616161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F02AtanDown ^ 2) = (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) := pow_two q11EdgeS000G034082F02AtanDown
  have hBridge8 : (q11EdgeS000G034082F02AtanDown ^ 2) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F02AtanDown ^ 2)) = N3.frac (-184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F02AtanH1 = N3.frac (2466839312210026708185016492101182768903422489810687292247648307894249237096492954611761652513368507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_921ff7a994709cdc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F02AtanH2 = N3.frac (1224291655414565606687672018011348028564596305224412739302681485676638945893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e1a2826ec4025b9f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-184363160221006616161 : Int) * (1224291655414565606687672018011348028564596305224412739302681485676638945893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-225714278624436981233578524649923462701233511246657041184749140414546180146880664759557898376773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH2) = N3.frac (-225714278624436981233578524649923462701233511246657041184749140414546180146880664759557898376773) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-225714278624436981233578524649923462701233511246657041184749140414546180146880664759557898376773 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466839312210026708185016492101182768903422489810687292247648307894249237096492954611761652513368507 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH2)) = N3.frac (2466839312210026708185016492101182768903422489810687292247648307894249237096492954611761652513368507) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466839312210026708185016492101182768903422489810687292247648307894249237096492954611761652513368507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466839312210026708185016492101182768903422489810687292247648307894249237096492954611761652513368507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH2)) = q11EdgeS000G034082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F02AtanDown ^ 2) 1 4 q11EdgeS000G034082F02AtanH2 q11EdgeS000G034082F02AtanH1 q11EdgeS000G034082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9f3352019b0fa096 : q11EdgeS000G034082F02AtanH0 = N3.frac (8947041033279781808241150076871988851160576726659641759986179244968778597112638335238368936463714276962896447671022369906213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G034082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F02AtanH0_exact : hsum (-q11EdgeS000G034082F02AtanDown ^ 2) 0 6 = q11EdgeS000G034082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G034082F02AtanDown = N3.frac (13578039631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13578039631 : Int) * (13578039631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184363160221006616161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F02AtanDown ^ 2) = (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) := pow_two q11EdgeS000G034082F02AtanDown
  have hBridge8 : (q11EdgeS000G034082F02AtanDown ^ 2) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F02AtanDown ^ 2)) = N3.frac (-184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F02AtanH0 = N3.frac (8947041033279781808241150076871988851160576726659641759986179244968778597112638335238368936463714276962896447671022369906213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9f3352019b0fa096
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F02AtanH1 = N3.frac (2466839312210026708185016492101182768903422489810687292247648307894249237096492954611761652513368507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_921ff7a994709cdc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-184363160221006616161 : Int) * (2466839312210026708185016492101182768903422489810687292247648307894249237096492954611761652513368507 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-454794291356454916609854118447293391853845493617711972055425444565413175716404153352212651963308962508043214547694641627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH1) = N3.frac (-454794291356454916609854118447293391853845493617711972055425444565413175716404153352212651963308962508043214547694641627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-454794291356454916609854118447293391853845493617711972055425444565413175716404153352212651963308962508043214547694641627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947041033279781808241150076871988851160576726659641759986179244968778597112638335238368936463714276962896447671022369906213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH1)) = N3.frac (8947041033279781808241150076871988851160576726659641759986179244968778597112638335238368936463714276962896447671022369906213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947041033279781808241150076871988851160576726659641759986179244968778597112638335238368936463714276962896447671022369906213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947041033279781808241150076871988851160576726659641759986179244968778597112638335238368936463714276962896447671022369906213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082F02AtanDown ^ 2)) * q11EdgeS000G034082F02AtanH1)) = q11EdgeS000G034082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F02AtanDown ^ 2) 0 5 q11EdgeS000G034082F02AtanH1 q11EdgeS000G034082F02AtanH0 q11EdgeS000G034082F02AtanH1_exact hBridge33
theorem q11EdgeS000G034082F02AtanP0_exact : (q11EdgeS000G034082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G034082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G034082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_01e480b9fbc4fb00 : q11EdgeS000G034082F02AtanP1 = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G034082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F02AtanP1_exact : (q11EdgeS000G034082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G034082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G034082F02AtanP1 = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_01e480b9fbc4fb00
  have hBridge2 : q11EdgeS000G034082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082F02AtanDown = N3.frac (13578039631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13578039631 : Int) * (13578039631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184363160221006616161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F02AtanDown ^ 2) = (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) := pow_two q11EdgeS000G034082F02AtanDown
  have hBridge10 : (q11EdgeS000G034082F02AtanDown ^ 2) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (184363160221006616161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184363160221006616161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F02AtanP0 * (q11EdgeS000G034082F02AtanDown ^ 2)) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184363160221006616161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (184363160221006616161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F02AtanP0 * (q11EdgeS000G034082F02AtanDown ^ 2)) = q11EdgeS000G034082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F02AtanDown ^ 2) 0 q11EdgeS000G034082F02AtanP0 q11EdgeS000G034082F02AtanP1 q11EdgeS000G034082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_99adfdf59ddfac0c : q11EdgeS000G034082F02AtanP2 = N3.frac (33989774846676556321541981906935586377921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G034082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F02AtanP2_exact : (q11EdgeS000G034082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G034082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G034082F02AtanP2 = N3.frac (33989774846676556321541981906935586377921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_99adfdf59ddfac0c
  have hBridge2 : q11EdgeS000G034082F02AtanP1 = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_01e480b9fbc4fb00
  have hBridge3 : q11EdgeS000G034082F02AtanDown = N3.frac (13578039631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13578039631 : Int) * (13578039631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184363160221006616161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F02AtanDown ^ 2) = (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) := pow_two q11EdgeS000G034082F02AtanDown
  have hBridge10 : (q11EdgeS000G034082F02AtanDown ^ 2) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (184363160221006616161 : Int) * (184363160221006616161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (33989774846676556321541981906935586377921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F02AtanP1 * (q11EdgeS000G034082F02AtanDown ^ 2)) = N3.frac (33989774846676556321541981906935586377921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33989774846676556321541981906935586377921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (33989774846676556321541981906935586377921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F02AtanP1 * (q11EdgeS000G034082F02AtanDown ^ 2)) = q11EdgeS000G034082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F02AtanDown ^ 2) 1 q11EdgeS000G034082F02AtanP1 q11EdgeS000G034082F02AtanP2 q11EdgeS000G034082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_85361a33d6512759 : q11EdgeS000G034082F02AtanP3 = N3.frac (6266462305933770544295714166497797512039789752736646732181281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G034082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F02AtanP3_exact : (q11EdgeS000G034082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G034082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G034082F02AtanP3 = N3.frac (6266462305933770544295714166497797512039789752736646732181281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85361a33d6512759
  have hBridge2 : q11EdgeS000G034082F02AtanP2 = N3.frac (33989774846676556321541981906935586377921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_99adfdf59ddfac0c
  have hBridge3 : q11EdgeS000G034082F02AtanDown = N3.frac (13578039631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13578039631 : Int) * (13578039631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184363160221006616161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F02AtanDown ^ 2) = (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) := pow_two q11EdgeS000G034082F02AtanDown
  have hBridge10 : (q11EdgeS000G034082F02AtanDown ^ 2) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33989774846676556321541981906935586377921 : Int) * (184363160221006616161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6266462305933770544295714166497797512039789752736646732181281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F02AtanP2 * (q11EdgeS000G034082F02AtanDown ^ 2)) = N3.frac (6266462305933770544295714166497797512039789752736646732181281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6266462305933770544295714166497797512039789752736646732181281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6266462305933770544295714166497797512039789752736646732181281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F02AtanP2 * (q11EdgeS000G034082F02AtanDown ^ 2)) = q11EdgeS000G034082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F02AtanDown ^ 2) 2 q11EdgeS000G034082F02AtanP2 q11EdgeS000G034082F02AtanP3 q11EdgeS000G034082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_27bc861b3f76e223 : q11EdgeS000G034082F02AtanP4 = N3.frac (1155304794127766317796157617562911031232342464945425429390823841665403336236282241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G034082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F02AtanP4_exact : (q11EdgeS000G034082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G034082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G034082F02AtanP4 = N3.frac (1155304794127766317796157617562911031232342464945425429390823841665403336236282241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27bc861b3f76e223
  have hBridge2 : q11EdgeS000G034082F02AtanP3 = N3.frac (6266462305933770544295714166497797512039789752736646732181281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85361a33d6512759
  have hBridge3 : q11EdgeS000G034082F02AtanDown = N3.frac (13578039631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13578039631 : Int) * (13578039631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184363160221006616161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F02AtanDown ^ 2) = (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) := pow_two q11EdgeS000G034082F02AtanDown
  have hBridge10 : (q11EdgeS000G034082F02AtanDown ^ 2) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6266462305933770544295714166497797512039789752736646732181281 : Int) * (184363160221006616161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1155304794127766317796157617562911031232342464945425429390823841665403336236282241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F02AtanP3 * (q11EdgeS000G034082F02AtanDown ^ 2)) = N3.frac (1155304794127766317796157617562911031232342464945425429390823841665403336236282241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1155304794127766317796157617562911031232342464945425429390823841665403336236282241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1155304794127766317796157617562911031232342464945425429390823841665403336236282241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F02AtanP3 * (q11EdgeS000G034082F02AtanDown ^ 2)) = q11EdgeS000G034082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F02AtanDown ^ 2) 3 q11EdgeS000G034082F02AtanP3 q11EdgeS000G034082F02AtanP4 q11EdgeS000G034082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cc2eff87c607676b : q11EdgeS000G034082F02AtanP5 = N3.frac (212995642863874445275222231621449526542235861588886853665943394138999834573576734727462411638347896801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G034082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F02AtanP5_exact : (q11EdgeS000G034082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G034082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G034082F02AtanP5 = N3.frac (212995642863874445275222231621449526542235861588886853665943394138999834573576734727462411638347896801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc2eff87c607676b
  have hBridge2 : q11EdgeS000G034082F02AtanP4 = N3.frac (1155304794127766317796157617562911031232342464945425429390823841665403336236282241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27bc861b3f76e223
  have hBridge3 : q11EdgeS000G034082F02AtanDown = N3.frac (13578039631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13578039631 : Int) * (13578039631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184363160221006616161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F02AtanDown ^ 2) = (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) := pow_two q11EdgeS000G034082F02AtanDown
  have hBridge10 : (q11EdgeS000G034082F02AtanDown ^ 2) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1155304794127766317796157617562911031232342464945425429390823841665403336236282241 : Int) * (184363160221006616161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (212995642863874445275222231621449526542235861588886853665943394138999834573576734727462411638347896801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F02AtanP4 * (q11EdgeS000G034082F02AtanDown ^ 2)) = N3.frac (212995642863874445275222231621449526542235861588886853665943394138999834573576734727462411638347896801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (212995642863874445275222231621449526542235861588886853665943394138999834573576734727462411638347896801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (212995642863874445275222231621449526542235861588886853665943394138999834573576734727462411638347896801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F02AtanP4 * (q11EdgeS000G034082F02AtanDown ^ 2)) = q11EdgeS000G034082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F02AtanDown ^ 2) 4 q11EdgeS000G034082F02AtanP4 q11EdgeS000G034082F02AtanP5 q11EdgeS000G034082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_359b0bc460de8a3b : q11EdgeS000G034082F02AtanP6 = N3.frac (39268549831688788860568778624220198241766009074804903841215148975999616167893332836881679515658599588097983936480246800961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G034082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F02AtanP6_exact : (q11EdgeS000G034082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G034082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G034082F02AtanP6 = N3.frac (39268549831688788860568778624220198241766009074804903841215148975999616167893332836881679515658599588097983936480246800961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_359b0bc460de8a3b
  have hBridge2 : q11EdgeS000G034082F02AtanP5 = N3.frac (212995642863874445275222231621449526542235861588886853665943394138999834573576734727462411638347896801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc2eff87c607676b
  have hBridge3 : q11EdgeS000G034082F02AtanDown = N3.frac (13578039631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13578039631 : Int) * (13578039631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184363160221006616161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F02AtanDown ^ 2) = (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanDown) := pow_two q11EdgeS000G034082F02AtanDown
  have hBridge10 : (q11EdgeS000G034082F02AtanDown ^ 2) = N3.frac (184363160221006616161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (212995642863874445275222231621449526542235861588886853665943394138999834573576734727462411638347896801 : Int) * (184363160221006616161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (39268549831688788860568778624220198241766009074804903841215148975999616167893332836881679515658599588097983936480246800961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F02AtanP5 * (q11EdgeS000G034082F02AtanDown ^ 2)) = N3.frac (39268549831688788860568778624220198241766009074804903841215148975999616167893332836881679515658599588097983936480246800961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39268549831688788860568778624220198241766009074804903841215148975999616167893332836881679515658599588097983936480246800961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (39268549831688788860568778624220198241766009074804903841215148975999616167893332836881679515658599588097983936480246800961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F02AtanP5 * (q11EdgeS000G034082F02AtanDown ^ 2)) = q11EdgeS000G034082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F02AtanDown ^ 2) 5 q11EdgeS000G034082F02AtanP5 q11EdgeS000G034082F02AtanP6 q11EdgeS000G034082F02AtanP5_exact hBridge19
def q11EdgeS000G034082F02AtanSeries : QI := ⟨((146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173 : Rat) / (3465 * 2 ^ 520)), ((146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS000G034082F02AtanShifted : QI := ⟨((146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173 : Rat) / (3465 * 2 ^ 520)), ((146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS000G034082F02AtanPositive : QI := ⟨((353527601386129944963342012176978936249822986290924444173899925537008025605432413785116087218521487105104955808605712169712500845218553521204366372838550801808561812078838889 : Rat) / (66089630126953125 * 2 ^ 520)), ((353527601386336260171515983487477435884002179778583120714925717755787510112567204314184075394696019156043527459120880727769349716239797968252715732209396078991644822181526423 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS000G034082F02AtanValue : QI := ⟨((428382869177 : Rat) / 274877906944), ((856765738355 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c8ecb248299fe6c3 : q11EdgeS000G034082F02AtanSeries.lo = N3.frac (146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4718b769f2d24079 : q11EdgeS000G034082F02AtanSeries.hi = N3.frac (146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F02AtanSeries_exact : atser q11EdgeS000G034082F02AtanRatio = q11EdgeS000G034082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G034082F02AtanRatio q11EdgeS000G034082F02AtanDown q11EdgeS000G034082F02AtanUp q11EdgeS000G034082F02AtanH0 q11EdgeS000G034082F02AtanP6 q11EdgeS000G034082F02AtanSeries
    q11EdgeS000G034082F02AtanDown_exact q11EdgeS000G034082F02AtanUp_exact q11EdgeS000G034082F02AtanH0_exact q11EdgeS000G034082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F02AtanDown = N3.frac (13578039631) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G034082F02AtanUp = N3.frac (848627477) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G034082F02AtanH0 = N3.frac (8947041033279781808241150076871988851160576726659641759986179244968778597112638335238368936463714276962896447671022369906213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9f3352019b0fa096
  have hBridge7 : q11EdgeS000G034082F02AtanP6 = N3.frac (39268549831688788860568778624220198241766009074804903841215148975999616167893332836881679515658599588097983936480246800961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_359b0bc460de8a3b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (13578039631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13578039631 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G034082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13578039631 : Int) * (8947041033279781808241150076871988851160576726659641759986179244968778597112638335238368936463714276962896447671022369906213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (121483277730056067303331178148786561134848471139400870065354931800455733149259985486836437251103633446062718283026259388874101867127403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanH0) = N3.frac (121483277730056067303331178148786561134848471139400870065354931800455733149259985486836437251103633446062718283026259388874101867127403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13578039631 : Int) * (39268549831688788860568778624220198241766009074804903841215148975999616167893332836881679515658599588097983936480246800961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (533189925866568754807194209360927508197375390646406627949163423993691856168444023039853102921453350273154701800730177712109426885391 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanP6) = N3.frac (533189925866568754807194209360927508197375390646406627949163423993691856168444023039853102921453350273154701800730177712109426885391) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (533189925866568754807194209360927508197375390646406627949163423993691856168444023039853102921453350273154701800730177712109426885391 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (41014609682043750369784169950840577553644260818954355996089494153360912012957232541527161763188719251781130907748475208623802068107 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanP6) / (13 : Rat)) = N3.frac (41014609682043750369784169950840577553644260818954355996089494153360912012957232541527161763188719251781130907748475208623802068107) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((121483277730056067303331178148786561134848471139400870065354931800455733149259985486836437251103633446062718283026259388874101867127403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (41014609682043750369784169950840577553644260818954355996089494153360912012957232541527161763188719251781130907748475208623802068107 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanH0) - ((q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanP6) / (13 : Rat))) = N3.frac (146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((121483277730056067303331178148786561134848471139400870065354931800455733149259985486836437251103633446062718283026259388874101867127403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (41014609682043750369784169950840577553644260818954355996089494153360912012957232541527161763188719251781130907748475208623802068107 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (146864271099279658812424438842014168415768019948256856703208567408406806016170628056911806421830780426368785142876965422011184683952805968366586100249848931683 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanH0) + ((q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanP6) / (13 : Rat))) = N3.frac (146864271099279658812424438842014168415768019948256856703208567408406806016170628056911806421830780426368785142876965422011184683952805968366586100249848931683) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((848627477 : Int) * 1099511627776 - (13578039631 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G034082F02AtanUp - q11EdgeS000G034082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((146864271099279658812424438842014168415768019948256856703208567408406806016170628056911806421830780426368785142876965422011184683952805968366586100249848931683 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanH0) + ((q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G034082F02AtanUp - q11EdgeS000G034082F02AtanDown)) = N3.frac (146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G034082F02AtanSeries.lo = N3.frac (146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8ecb248299fe6c3
  have hBridge52 : q11EdgeS000G034082F02AtanSeries.hi = N3.frac (146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4718b769f2d24079
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanH0) - ((q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanP6) / (13 : Rat))) = q11EdgeS000G034082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanH0) + ((q11EdgeS000G034082F02AtanDown * q11EdgeS000G034082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G034082F02AtanUp - q11EdgeS000G034082F02AtanDown)) = q11EdgeS000G034082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_519733283c6270fe : q11EdgeS000G034082F02AtanShifted.lo = N3.frac (146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7c42c95e9d49b56 : q11EdgeS000G034082F02AtanShifted.hi = N3.frac (146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F02AtanShifted_exact : atanS q11EdgeS000G034082F02AtanReduced = q11EdgeS000G034082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G034082F02AtanReduced q11EdgeS000G034082F02AtanRatio q11EdgeS000G034082F02AtanIndex q11EdgeS000G034082F02AtanSeries q11EdgeS000G034082F02AtanShifted
    q11EdgeS000G034082F02AtanIndex_exact q11EdgeS000G034082F02AtanRatio_exact q11EdgeS000G034082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F02AtanSeries.lo = N3.frac (146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8ecb248299fe6c3
  have hBridge5 : q11EdgeS000G034082F02AtanSeries.hi = N3.frac (146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4718b769f2d24079
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G034082F02AtanSeries.lo) = N3.frac (146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G034082F02AtanSeries.hi) = N3.frac (146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G034082F02AtanShifted.lo = N3.frac (146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_519733283c6270fe
  have hBridge17 : q11EdgeS000G034082F02AtanShifted.hi = N3.frac (146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7c42c95e9d49b56
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G034082F02AtanSeries.lo) = q11EdgeS000G034082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G034082F02AtanSeries.hi) = q11EdgeS000G034082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G034082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fd0267035ca70c87 : q11EdgeS000G034082F02AtanPositive.lo = N3.frac (353527601386129944963342012176978936249822986290924444173899925537008025605432413785116087218521487105104955808605712169712500845218553521204366372838550801808561812078838889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_787432b4ff1b40b4 : q11EdgeS000G034082F02AtanPositive.hi = N3.frac (353527601386336260171515983487477435884002179778583120714925717755787510112567204314184075394696019156043527459120880727769349716239797968252715732209396078991644822181526423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F02AtanPositive_exact : atanP q11EdgeS000G034082F02AtanMagnitude = q11EdgeS000G034082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G034082F02AtanMagnitude q11EdgeS000G034082F02AtanReduced q11EdgeS000G034082F02AtanShifted q11EdgeS000G034082F02AtanPositive
    q11EdgeS000G034082F02AtanReduced_exact q11EdgeS000G034082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F02AtanMagnitude = N3.frac (6135057603557482344821) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (1 : Int) * 75762777925000000000 < (6135057603557482344821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6059294825632482344820 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G034082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G034082F02AtanShifted.lo = N3.frac (146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_519733283c6270fe
  have hBridge24 : q11EdgeS000G034082F02AtanShifted.hi = N3.frac (146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7c42c95e9d49b56
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (146864271110096517539269351923751402817001341197675749267542692446133784881272541131922294295547641073483784822945765738346858632285533204095320008836144391523 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (353527601386129944963342012176978936249822986290924444173899925537008025605432413785116087218521487105104955808605712169712500845218553521204366372838550801808561812078838889 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082F02AtanShifted.hi) = N3.frac (353527601386129944963342012176978936249822986290924444173899925537008025605432413785116087218521487105104955808605712169712500845218553521204366372838550801808561812078838889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (146864271099279658812424154610769071852577957343959097378006120653679330662483575156717323630710530632747272359645946524186769840715615271433390337301516950173 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (353527601386336260171515983487477435884002179778583120714925717755787510112567204314184075394696019156043527459120880727769349716239797968252715732209396078991644822181526423 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082F02AtanShifted.lo) = N3.frac (353527601386336260171515983487477435884002179778583120714925717755787510112567204314184075394696019156043527459120880727769349716239797968252715732209396078991644822181526423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G034082F02AtanPositive.lo = N3.frac (353527601386129944963342012176978936249822986290924444173899925537008025605432413785116087218521487105104955808605712169712500845218553521204366372838550801808561812078838889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd0267035ca70c87
  have hBridge46 : q11EdgeS000G034082F02AtanPositive.hi = N3.frac (353527601386336260171515983487477435884002179778583120714925717755787510112567204314184075394696019156043527459120880727769349716239797968252715732209396078991644822181526423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_787432b4ff1b40b4
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (353527601386129944963342012176978936249822986290924444173899925537008025605432413785116087218521487105104955808605712169712500845218553521204366372838550801808561812078838889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (353527601386129944963342012176978936249822986290924444173899925537008025605432413785116087218521487105104955808605712169712500845218553521204366372838550801808561812078838889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082F02AtanShifted.hi) = q11EdgeS000G034082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (353527601386336260171515983487477435884002179778583120714925717755787510112567204314184075394696019156043527459120880727769349716239797968252715732209396078991644822181526423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (353527601386336260171515983487477435884002179778583120714925717755787510112567204314184075394696019156043527459120880727769349716239797968252715732209396078991644822181526423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082F02AtanShifted.lo) = q11EdgeS000G034082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G034082F02AtanValue_exact : atanI q11EdgeS000G034082F02AtanArgument = q11EdgeS000G034082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G034082F02AtanArgument q11EdgeS000G034082F02AtanMagnitude q11EdgeS000G034082F02AtanPositive q11EdgeS000G034082F02AtanValue
    q11EdgeS000G034082F02AtanMagnitude_exact q11EdgeS000G034082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F02AtanArgument = N3.frac (6135057603557482344821) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (0 : Int) * 75762777925000000000 ≤ (6135057603557482344821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6135057603557482344821 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G034082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082F02AtanPositive.lo = N3.frac (353527601386129944963342012176978936249822986290924444173899925537008025605432413785116087218521487105104955808605712169712500845218553521204366372838550801808561812078838889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd0267035ca70c87
  have hBridge10 : q11EdgeS000G034082F02AtanPositive.hi = N3.frac (353527601386336260171515983487477435884002179778583120714925717755787510112567204314184075394696019156043527459120880727769349716239797968252715732209396078991644822181526423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_787432b4ff1b40b4
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1713531476708 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (353527601386129944963342012176978936249822986290924444173899925537008025605432413785116087218521487105104955808605712169712500845218553521204366372838550801808561812078838889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15706490865300400004076475674448542033045463312904687087241595946700154224300643762337720846521383194874265656408555925091458019794747128738278196185148332316365288441380864 rfl
  have hInt13 : (353527601386129944963342012176978936249822986290924444173899925537008025605432413785116087218521487105104955808605712169712500845218553521204366372838550801808561812078838889 : Int) * 1099511627776 < ((1713531476708 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 211139478261902231587837570315704079215567830477879702823950495862361917866543302891072896551663774895682181553631356995847297858835110609857388765758608467683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS000G034082F02AtanPositive.lo) = N3.frac (1713531476708) 1099511627776 := root129_rdn_cert (1713531476708 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1713531476710 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (353527601386336260171515983487477435884002179778583120714925717755787510112567204314184075394696019156043527459120880727769349716239797968252715732209396078991644822181526423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15706492112405264612691680466401478070882180235254344446235230571584702589788620868108299450888889146657788694469304725949059592496532085907501186854903940452188709084725247 rfl
  have hInt17 : (353527601386336260171515983487477435884002179778583120714925717755787510112567204314184075394696019156043527459120880727769349716239797968252715732209396078991644822181526423 : Int) * 1099511627776 ≤ (1713531476710 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 211139477014797366979222365523751143177731113555530045464956861237477369501055325785302317947296268943898658515570608194989696286133325652688165775088852859547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS000G034082F02AtanPositive.hi) = N3.frac (1713531476710) 1099511627776 := root129_rup_cert (1713531476710 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G034082F02AtanValue.lo = N3.frac (428382869177) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G034082F02AtanValue.hi = N3.frac (856765738355) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713531476708 : Int) * 274877906944 = (428382869177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G034082F02AtanPositive.lo) = q11EdgeS000G034082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713531476710 : Int) * 549755813888 = (856765738355 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G034082F02AtanPositive.hi) = q11EdgeS000G034082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G034082F02 : EV := ⟨⟨((3286822034179 : Rat) / 1099511627776), ((205426377143 : Rat) / 68719476736)⟩, ⟨((3497000879447 : Rat) / 2199023255552), ((3497000879491 : Rat) / 2199023255552)⟩, ⟨((428382869177 : Rat) / 274877906944), ((856765738355 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G034082F02AtU_exact : edge q11EdgeS000G034082F02U q11EdgeS000G034082Y = q11EdgeS000G034082F02 := by
  refine q11Edge082_exact q11EdgeS000G034082F02U q11EdgeS000G034082Y q11EdgeS000G034082F02LogArgument q11EdgeS000G034082F02AtanArgument q11EdgeS000G034082F02LogValue q11EdgeS000G034082F02AtanValue q11EdgeS000G034082F02
    q11EdgeS000G034082F02LogArgument_exact q11EdgeS000G034082F02AtanArgument_exact q11EdgeS000G034082F02LogValue_exact q11EdgeS000G034082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F02U = N3.frac (6135057603557482344821) (1250875650505354645000) := rfl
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
  have hInt18 : (0 : Int) * 1250875650505354645000 ≤ (6135057603557482344821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6135057603557482344821 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G034082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250175130101070929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250175130101070928 rfl
  have hInt22 : (0 : Int) * 250175130101070929 ≤ (15152555585000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15152555585000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G034082F02LogValue.lo = N3.frac (3497000879447) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G034082F02LogValue.hi = N3.frac (3497000879491) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3497000879447 : Int) * (2199023255552 : Int) = (3497000879447 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F02LogValue.lo) = N3.frac (3497000879447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497000879491 : Int) * (2199023255552 : Int) = (3497000879491 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F02LogValue.hi) = N3.frac (3497000879491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G034082F02AtanValue.lo = N3.frac (428382869177) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G034082F02AtanValue.hi = N3.frac (856765738355) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3497000879447 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297977623895 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F02LogValue.lo) - (1 : Rat)) = N3.frac (1297977623895) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (550140929053002145091245047808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6135057603557482344821 : Int) * (1297977623895 : Int) * (550140929053002145091245047808000 : Int) = (1592633498144898766595834927819559 : Int) * 1250875650505354645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F02LogValue.lo) - (1 : Rat))) = N3.frac (1592633498144898766595834927819559) (550140929053002145091245047808000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074494002056644814631337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15152555585000000 : Int) * (428382869177 : Int) * (1074494002056644814631337984 : Int) = (101423363076035557867890625 : Int) * 250175130101070929 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G034082Y * q11EdgeS000G034082F02AtanValue.lo) = N3.frac (101423363076035557867890625) (1074494002056644814631337984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (550140929053002145091245047808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074494002056644814631337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (550140929053002145091245047808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1592633498144898766595834927819559 : Int) * 1074494002056644814631337984 + (101423363076035557867890625 : Int) * 550140929053002145091245047808000) * (550140929053002145091245047808000 : Int) = (1644562260039828972224194927819559 : Int) * 550140929053002145091245047808000 * 1074494002056644814631337984 := rfl
  have hBridge57 : ((q11EdgeS000G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F02AtanValue.lo)) = N3.frac (1644562260039828972224194927819559) (550140929053002145091245047808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497000879491 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297977623939 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F02LogValue.hi) - (1 : Rat)) = N3.frac (1297977623939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6135057603557482344821 : Int) * (1297977623939 : Int) * (2750704645265010725456225239040000 : Int) = (7963167490994436367535703862269919 : Int) * 1250875650505354645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F02LogValue.hi) - (1 : Rat))) = N3.frac (7963167490994436367535703862269919) (2750704645265010725456225239040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15152555585000000 : Int) * (856765738355 : Int) * (2148988004113289629262675968 : Int) = (202846726152307874416796875 : Int) * 250175130101070929 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G034082Y * q11EdgeS000G034082F02AtanValue.hi) = N3.frac (202846726152307874416796875) (2148988004113289629262675968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7963167490994436367535703862269919 : Int) * 2148988004113289629262675968 + (202846726152307874416796875 : Int) * 2750704645265010725456225239040000) * (2750704645265010725456225239040000 : Int) = (8222811300469390446789203862269919 : Int) * 2750704645265010725456225239040000 * 2148988004113289629262675968 := rfl
  have hBridge77 : ((q11EdgeS000G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F02AtanValue.hi)) = N3.frac (8222811300469390446789203862269919) (2750704645265010725456225239040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (550140929053002145091245047808000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3286822034179 : Int) * 550140929053002145091245047808000 ≤ (1644562260039828972224194927819559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 256321207213108697955477470838784 rfl
  have hInt80 : (1644562260039828972224194927819559 : Int) * 1099511627776 < ((3286822034179 : Int)+1) * 550140929053002145091245047808000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293819721839893447135767576969215 rfl
  have hBridge81 : (rdn ((q11EdgeS000G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F02AtanValue.lo))) = N3.frac (3286822034179) 1099511627776 := root129_rdn_cert (3286822034179 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2750704645265010725456225239040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3286822034288 : Int)-1) * 2750704645265010725456225239040000 < (8222811300469390446789203862269919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1343668144797554997979099005190143 rfl
  have hInt84 : (8222811300469390446789203862269919 : Int) * 1099511627776 ≤ (3286822034288 : Int) * 2750704645265010725456225239040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1407036500467455727477126233849856 rfl
  have hBridge85 : (rup ((q11EdgeS000G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F02AtanValue.hi))) = N3.frac (3286822034288) 1099511627776 := root129_rup_cert (3286822034288 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G034082F02.g.lo = N3.frac (3286822034179) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3286822034179 : Int) * 1099511627776 = (3286822034179 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F02AtanValue.lo))) = q11EdgeS000G034082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G034082F02.g.hi = N3.frac (205426377143) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3286822034288 : Int) * 68719476736 = (205426377143 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F02AtanValue.hi))) = q11EdgeS000G034082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G034082F02.l.lo = N3.frac (3497000879447) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3497000879447 : Int) * 2199023255552 = (3497000879447 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F02LogValue.lo) = q11EdgeS000G034082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G034082F02.l.hi = N3.frac (3497000879491) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497000879491 : Int) * 2199023255552 = (3497000879491 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F02LogValue.hi) = q11EdgeS000G034082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G034082F02.a.lo = N3.frac (428382869177) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (428382869177 : Int) * 274877906944 = (428382869177 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G034082F02AtanValue.lo = q11EdgeS000G034082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G034082F02.a.hi = N3.frac (856765738355) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (856765738355 : Int) * 549755813888 = (856765738355 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G034082F02AtanValue.hi = q11EdgeS000G034082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G034082F02_exact : edge (q11EdgeS000G034082X + frequencyEdge 2) q11EdgeS000G034082Y = q11EdgeS000G034082F02 := by
  rw [q11EdgeS000G034082F02U_exact]
  exact q11EdgeS000G034082F02AtU_exact

end Li2Lean.P0.Q11Data
end
