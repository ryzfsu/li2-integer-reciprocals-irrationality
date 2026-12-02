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
def q11EdgeS000G034082E2U : Rat := ((506117176283386442321 : Rat) / 1250875650505354645000)
def q11EdgeS000G034082E2LogArgument : Rat := ((261894594647981335194315686683353459867041 : Rat) / 1564689893027194140345171817223076025000000)
def q11EdgeS000G034082E2AtanArgument : Rat := ((506117176283386442321 : Rat) / 75762777925000000000)
theorem q11EdgeS000G034082E2U_exact : q11EdgeS000G034082X - 2 = q11EdgeS000G034082E2U := by
  have hBridge1 : q11EdgeS000G034082X = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007868477294095732321 : Int) * 1 - (2 : Int) * 1250875650505354645000) * (1250875650505354645000 : Int) = (506117176283386442321 : Int) * 1250875650505354645000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G034082X - (2 : Rat)) = N3.frac (506117176283386442321) (1250875650505354645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G034082E2U = N3.frac (506117176283386442321) (1250875650505354645000) := rfl
  have hInt9 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (506117176283386442321 : Int) * 1250875650505354645000 = (506117176283386442321 : Int) * 1250875650505354645000 := rfl
  have hBridge12 : (q11EdgeS000G034082X - (2 : Rat)) = q11EdgeS000G034082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G034082E2LogArgument_exact : q11EdgeS000G034082E2U ^ 2 + q11EdgeS000G034082Y ^ 2 = q11EdgeS000G034082E2LogArgument := by
  have hBridge1 : q11EdgeS000G034082E2U = N3.frac (506117176283386442321) (1250875650505354645000) := rfl
  have hInt2 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (506117176283386442321 : Int) * (506117176283386442321 : Int) * (1564689893027194140345171817223076025000000 : Int) = (256154596129068467888690686683353459867041 : Int) * 1250875650505354645000 * 1250875650505354645000 := rfl
  have hBridge6 : (q11EdgeS000G034082E2U * q11EdgeS000G034082E2U) = N3.frac (256154596129068467888690686683353459867041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E2U ^ 2) = (q11EdgeS000G034082E2U * q11EdgeS000G034082E2U) := pow_two q11EdgeS000G034082E2U
  have hBridge8 : (q11EdgeS000G034082E2U ^ 2) = N3.frac (256154596129068467888690686683353459867041) (1564689893027194140345171817223076025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((256154596129068467888690686683353459867041 : Int) * 62587595721087765613806872688923041 + (229599940756514692225000000000000 : Int) * 1564689893027194140345171817223076025000000) * (1564689893027194140345171817223076025000000 : Int) = (261894594647981335194315686683353459867041 : Int) * 1564689893027194140345171817223076025000000 * 62587595721087765613806872688923041 := rfl
  have hBridge21 : ((q11EdgeS000G034082E2U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = N3.frac (261894594647981335194315686683353459867041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G034082E2LogArgument = N3.frac (261894594647981335194315686683353459867041) (1564689893027194140345171817223076025000000) := rfl
  have hInt23 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261894594647981335194315686683353459867041 : Int) * 1564689893027194140345171817223076025000000 = (261894594647981335194315686683353459867041 : Int) * 1564689893027194140345171817223076025000000 := rfl
  have hBridge26 : ((q11EdgeS000G034082E2U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = q11EdgeS000G034082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G034082E2AtanArgument_exact : q11EdgeS000G034082E2U / q11EdgeS000G034082Y = q11EdgeS000G034082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G034082E2U = N3.frac (506117176283386442321) (1250875650505354645000) := rfl
  have hBridge2 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15152555585000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (506117176283386442321 : Int) * 250175130101070929 * (75762777925000000000 : Int) = (506117176283386442321 : Int) * 1250875650505354645000 * (15152555585000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G034082E2U / q11EdgeS000G034082Y) = N3.frac (506117176283386442321) (75762777925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G034082E2AtanArgument = N3.frac (506117176283386442321) (75762777925000000000) := rfl
  have hInt10 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (506117176283386442321 : Int) * 75762777925000000000 = (506117176283386442321 : Int) * 75762777925000000000 := rfl
  have hBridge13 : (q11EdgeS000G034082E2U / q11EdgeS000G034082Y) = q11EdgeS000G034082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G034082E2LogK : Int := -2
def q11EdgeS000G034082E2LogDown : Rat := ((184034007857 : Rat) / 274877906944)
def q11EdgeS000G034082E2LogUp : Rat := ((736136031429 : Rat) / 1099511627776)
def q11EdgeS000G034082E2LogY : Rat := ((-90843899087 : Rat) / 458911914801)
theorem q11EdgeS000G034082E2LogK_exact : logRed q11EdgeS000G034082E2LogArgument = q11EdgeS000G034082E2LogK := by
  have hBridge1 : q11EdgeS000G034082E2LogArgument = N3.frac (261894594647981335194315686683353459867041) (1564689893027194140345171817223076025000000) := rfl
  have hInt2 : (1564689893027194140345171817223076025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (63060872545767793701009006094186934990561 : Int) * 261894594647981335194315686683353459867041 + (-10554999893026622235548914530300042001026 : Int) * 1564689893027194140345171817223076025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G034082E2LogArgument.num = (261894594647981335194315686683353459867041 : Int) ∧ q11EdgeS000G034082E2LogArgument.den = (1564689893027194140345171817223076025000000 : Nat) := N3.canonical hInt2 (63060872545767793701009006094186934990561) (-10554999893026622235548914530300042001026) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 261894594647981335194315686683353459867041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (261894594647981335194315686683353459867041 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 261894594647981335194315686683353459867041 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564689893027194140345171817223076025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564689893027194140345171817223076025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564689893027194140345171817223076025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195586236628399267543146477152884503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (261894594647981335194315686683353459867041 : Int) * 8 * (195586236628399267543146477152884503125000 : Int) = (261894594647981335194315686683353459867041 : Int) * 1564689893027194140345171817223076025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G034082E2LogArgument / pow2z (-3 : Int)) = N3.frac (261894594647981335194315686683353459867041) (195586236628399267543146477152884503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (195586236628399267543146477152884503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195586236628399267543146477152884503124999 rfl
  have hInt42 : (4 : Int) * 195586236628399267543146477152884503125000 < (261894594647981335194315686683353459867041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3338837430346935410361151438522367101122 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G034082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G034082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G034082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 261894594647981335194315686683353459867041 : Int) - (Nat.log2 1564689893027194140345171817223076025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS000G034082E2LogArgument (-3) he hBridge43
theorem q11EdgeS000G034082E2LogDown_exact : rdn (q11EdgeS000G034082E2LogArgument / pow2z q11EdgeS000G034082E2LogK) = q11EdgeS000G034082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G034082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G034082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G034082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G034082E2LogArgument = N3.frac (261894594647981335194315686683353459867041) (1564689893027194140345171817223076025000000) := rfl
  have hInt11 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (261894594647981335194315686683353459867041 : Int) * 4 * (391172473256798535086292954305769006250000 : Int) = (261894594647981335194315686683353459867041 : Int) * 1564689893027194140345171817223076025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G034082E2LogArgument / pow2z q11EdgeS000G034082E2LogK) = N3.frac (261894594647981335194315686683353459867041) (391172473256798535086292954305769006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (391172473256798535086292954305769006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (736136031428 : Int) * 391172473256798535086292954305769006250000 ≤ (261894594647981335194315686683353459867041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2519633020207024778628234213410017530816 rfl
  have hInt19 : (261894594647981335194315686683353459867041 : Int) * 1099511627776 < ((736136031428 : Int)+1) * 391172473256798535086292954305769006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388652840236591510307664720092358988719183 rfl
  have hBridge20 : (rdn (q11EdgeS000G034082E2LogArgument / pow2z q11EdgeS000G034082E2LogK)) = N3.frac (736136031428) 1099511627776 := root129_rdn_cert (736136031428 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G034082E2LogDown = N3.frac (184034007857) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (736136031428 : Int) * 274877906944 = (184034007857 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G034082E2LogArgument / pow2z q11EdgeS000G034082E2LogK)) = q11EdgeS000G034082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G034082E2LogUp_exact : rup (q11EdgeS000G034082E2LogArgument / pow2z q11EdgeS000G034082E2LogK) = q11EdgeS000G034082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G034082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G034082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G034082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G034082E2LogArgument = N3.frac (261894594647981335194315686683353459867041) (1564689893027194140345171817223076025000000) := rfl
  have hInt18 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (261894594647981335194315686683353459867041 : Int) * 4 * (391172473256798535086292954305769006250000 : Int) = (261894594647981335194315686683353459867041 : Int) * 1564689893027194140345171817223076025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G034082E2LogArgument / pow2z q11EdgeS000G034082E2LogK) = N3.frac (261894594647981335194315686683353459867041) (391172473256798535086292954305769006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (391172473256798535086292954305769006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((736136031429 : Int)-1) * 391172473256798535086292954305769006250000 < (261894594647981335194315686683353459867041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2519633020207024778628234213410017530815 rfl
  have hInt26 : (261894594647981335194315686683353459867041 : Int) * 1099511627776 ≤ (736136031429 : Int) * 391172473256798535086292954305769006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388652840236591510307664720092358988719184 rfl
  have hBridge27 : (rup (q11EdgeS000G034082E2LogArgument / pow2z q11EdgeS000G034082E2LogK)) = N3.frac (736136031429) 1099511627776 := root129_rup_cert (736136031429 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G034082E2LogUp = N3.frac (736136031429) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (736136031429 : Int) * 1099511627776 = (736136031429 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G034082E2LogArgument / pow2z q11EdgeS000G034082E2LogK)) = q11EdgeS000G034082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G034082E2LogY_exact : logCoordinate q11EdgeS000G034082E2LogDown = q11EdgeS000G034082E2LogY := by
  have hBridge1 : q11EdgeS000G034082E2LogDown = N3.frac (184034007857) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((184034007857 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-90843899087 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G034082E2LogDown - (1 : Rat)) = N3.frac (-90843899087) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((184034007857 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458911914801 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G034082E2LogDown + (1 : Rat)) = N3.frac (458911914801) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-90843899087 : Int) * 274877906944 * (458911914801 : Int) = (-90843899087 : Int) * 274877906944 * (458911914801 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G034082E2LogDown - (1 : Rat)) / (q11EdgeS000G034082E2LogDown + (1 : Rat))) = N3.frac (-90843899087) (458911914801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G034082E2LogDown = ((q11EdgeS000G034082E2LogDown - (1 : Rat)) / (q11EdgeS000G034082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G034082E2LogDown = N3.frac (-90843899087) (458911914801) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G034082E2LogY = N3.frac (-90843899087) (458911914801) := rfl
  have hInt23 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-90843899087 : Int) * 458911914801 = (-90843899087 : Int) * 458911914801 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G034082E2LogDown = q11EdgeS000G034082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G034082E2LogH0 : Rat := ((53877110613003175564565946952894270237829185003750771683618596369228071305770681106152615812865293257172449028634742404 : Rat) / 53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795)
def q11EdgeS000G034082E2LogH1 : Rat := ((86185386088272882604062489558514868391923100179115695236459014518521746744316406947804509219161 : Rat) / 252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795)
def q11EdgeS000G034082E2LogH2 : Rat := ((246664251659862634986026485892720380009808067212043626252336029654781984 : Rat) / 1198713719020993235053831898109844177819399057578848631835656575293062795)
def q11EdgeS000G034082E2LogH3 : Rat := ((167740981331474271817018278633039443712825655165 : Rat) / 1138378813472703029817944838047945197513360746159)
def q11EdgeS000G034082E2LogH4 : Rat := ((88550930630425350609916 : Rat) / 772200533669841037188537)
def q11EdgeS000G034082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082E2LogP1 : Rat := ((8252614001329039433569 : Rat) / 210600145546320282869601)
def q11EdgeS000G034082E2LogP2 : Rat := ((68105637854932098873813544547981408364077761 : Rat) / 44352421304131286876023824859010851851169899201)
def q11EdgeS000G034082E2LogP3 : Rat := ((562049540531057686572992292006504498458074586631790786406509759009 : Rat) / 9340626381981765467951936868388396190800512136978041287031090197088801)
def q11EdgeS000G034082E2LogP4 : Rat := ((4638377907627160102005001826120400327579812531776099371480841174668120321087592054773121 : Rat) / 1967137275539158842090206629220531499180653267295114669199316513581689888960657407840500438401)
def q11EdgeS000G034082E2LogP5 : Rat := ((38278742463939195385079670407075585317181614497273078634344905532047729183008528640609616938803813556646298849 : Rat) / 414279396538138798138119121793448394059028943086135581276886776853604683317748839087219680286702021188864970815948001)
def q11EdgeS000G034082E2LogP6 : Rat := ((315899686011173057185651254759861578438524379902514956695852379345757087841598274148954259327621413878170927035183566317555256662081 : Rat) / 87247301207773766021777206539893242406344232798617234661676809344021081706091387930694859908333273783434245502126467767008794490175479617601)
theorem q11EdgeS000G034082E2LogH6_exact : hsum (q11EdgeS000G034082E2LogY ^ 2) 6 0 = q11EdgeS000G034082E2LogH6 := by
  have hBridge1 : q11EdgeS000G034082E2LogY = N3.frac (-90843899087) (458911914801) := rfl
  have hInt2 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90843899087 : Int) * (-90843899087 : Int) * (210600145546320282869601 : Int) = (8252614001329039433569 : Int) * 458911914801 * 458911914801 := rfl
  have hBridge6 : (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) = N3.frac (8252614001329039433569) (210600145546320282869601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E2LogY ^ 2) = (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) := pow_two q11EdgeS000G034082E2LogY
  have hBridge8 : (q11EdgeS000G034082E2LogY ^ 2) = N3.frac (8252614001329039433569) (210600145546320282869601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G034082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G034082E2LogH5_exact : hsum (q11EdgeS000G034082E2LogY ^ 2) 5 1 = q11EdgeS000G034082E2LogH5 := by
  have hBridge1 : q11EdgeS000G034082E2LogY = N3.frac (-90843899087) (458911914801) := rfl
  have hInt2 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90843899087 : Int) * (-90843899087 : Int) * (210600145546320282869601 : Int) = (8252614001329039433569 : Int) * 458911914801 * 458911914801 := rfl
  have hBridge6 : (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) = N3.frac (8252614001329039433569) (210600145546320282869601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E2LogY ^ 2) = (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) := pow_two q11EdgeS000G034082E2LogY
  have hBridge8 : (q11EdgeS000G034082E2LogY ^ 2) = N3.frac (8252614001329039433569) (210600145546320282869601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8252614001329039433569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 210600145546320282869601 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH6)) = q11EdgeS000G034082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082E2LogY ^ 2) 5 0 q11EdgeS000G034082E2LogH6 q11EdgeS000G034082E2LogH5 q11EdgeS000G034082E2LogH6_exact hBridge32
theorem q11EdgeS000G034082E2LogH4_exact : hsum (q11EdgeS000G034082E2LogY ^ 2) 4 2 = q11EdgeS000G034082E2LogH4 := by
  have hBridge1 : q11EdgeS000G034082E2LogY = N3.frac (-90843899087) (458911914801) := rfl
  have hInt2 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90843899087 : Int) * (-90843899087 : Int) * (210600145546320282869601 : Int) = (8252614001329039433569 : Int) * 458911914801 * 458911914801 := rfl
  have hBridge6 : (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) = N3.frac (8252614001329039433569) (210600145546320282869601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E2LogY ^ 2) = (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) := pow_two q11EdgeS000G034082E2LogY
  have hBridge8 : (q11EdgeS000G034082E2LogY ^ 2) = N3.frac (8252614001329039433569) (210600145546320282869601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082E2LogH4 = N3.frac (88550930630425350609916) (772200533669841037188537) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2316601601009523111565611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8252614001329039433569 : Int) * (1 : Int) * (2316601601009523111565611 : Int) = (8252614001329039433569 : Int) * 210600145546320282869601 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH5) = N3.frac (8252614001329039433569) (2316601601009523111565611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2316601601009523111565611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (772200533669841037188537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2316601601009523111565611 + (8252614001329039433569 : Int) * 9) * (772200533669841037188537 : Int) = (88550930630425350609916 : Int) * 9 * 2316601601009523111565611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH5)) = N3.frac (88550930630425350609916) (772200533669841037188537) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (772200533669841037188537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (772200533669841037188537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88550930630425350609916 : Int) * 772200533669841037188537 = (88550930630425350609916 : Int) * 772200533669841037188537 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH5)) = q11EdgeS000G034082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082E2LogY ^ 2) 4 1 q11EdgeS000G034082E2LogH5 q11EdgeS000G034082E2LogH4 q11EdgeS000G034082E2LogH5_exact hBridge32
theorem q11EdgeS000G034082E2LogH3_exact : hsum (q11EdgeS000G034082E2LogY ^ 2) 3 3 = q11EdgeS000G034082E2LogH3 := by
  have hBridge1 : q11EdgeS000G034082E2LogY = N3.frac (-90843899087) (458911914801) := rfl
  have hInt2 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90843899087 : Int) * (-90843899087 : Int) * (210600145546320282869601 : Int) = (8252614001329039433569 : Int) * 458911914801 * 458911914801 := rfl
  have hBridge6 : (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) = N3.frac (8252614001329039433569) (210600145546320282869601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E2LogY ^ 2) = (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) := pow_two q11EdgeS000G034082E2LogY
  have hBridge8 : (q11EdgeS000G034082E2LogY ^ 2) = N3.frac (8252614001329039433569) (210600145546320282869601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082E2LogH3 = N3.frac (167740981331474271817018278633039443712825655165) (1138378813472703029817944838047945197513360746159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082E2LogH4 = N3.frac (88550930630425350609916) (772200533669841037188537) := rfl
  have hInt19 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (772200533669841037188537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (162625544781814718545420691149706456787622963737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8252614001329039433569 : Int) * (88550930630425350609916 : Int) * (162625544781814718545420691149706456787622963737 : Int) = (730776649951364753085369640476140989314670204 : Int) * 210600145546320282869601 * 772200533669841037188537 := rfl
  have hBridge23 : ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH4) = N3.frac (730776649951364753085369640476140989314670204) (162625544781814718545420691149706456787622963737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162625544781814718545420691149706456787622963737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1138378813472703029817944838047945197513360746159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 162625544781814718545420691149706456787622963737 + (730776649951364753085369640476140989314670204 : Int) * 7) * (1138378813472703029817944838047945197513360746159 : Int) = (167740981331474271817018278633039443712825655165 : Int) * 7 * 162625544781814718545420691149706456787622963737 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH4)) = N3.frac (167740981331474271817018278633039443712825655165) (1138378813472703029817944838047945197513360746159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1138378813472703029817944838047945197513360746159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1138378813472703029817944838047945197513360746159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167740981331474271817018278633039443712825655165 : Int) * 1138378813472703029817944838047945197513360746159 = (167740981331474271817018278633039443712825655165 : Int) * 1138378813472703029817944838047945197513360746159 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH4)) = q11EdgeS000G034082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082E2LogY ^ 2) 3 2 q11EdgeS000G034082E2LogH4 q11EdgeS000G034082E2LogH3 q11EdgeS000G034082E2LogH4_exact hBridge32
theorem q11EdgeS000G034082E2LogH2_exact : hsum (q11EdgeS000G034082E2LogY ^ 2) 2 4 = q11EdgeS000G034082E2LogH2 := by
  have hBridge1 : q11EdgeS000G034082E2LogY = N3.frac (-90843899087) (458911914801) := rfl
  have hInt2 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90843899087 : Int) * (-90843899087 : Int) * (210600145546320282869601 : Int) = (8252614001329039433569 : Int) * 458911914801 * 458911914801 := rfl
  have hBridge6 : (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) = N3.frac (8252614001329039433569) (210600145546320282869601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E2LogY ^ 2) = (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) := pow_two q11EdgeS000G034082E2LogY
  have hBridge8 : (q11EdgeS000G034082E2LogY ^ 2) = N3.frac (8252614001329039433569) (210600145546320282869601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082E2LogH2 = N3.frac (246664251659862634986026485892720380009808067212043626252336029654781984) (1198713719020993235053831898109844177819399057578848631835656575293062795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082E2LogH3 = N3.frac (167740981331474271817018278633039443712825655165) (1138378813472703029817944838047945197513360746159) := rfl
  have hInt19 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1138378813472703029817944838047945197513360746159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (239742743804198647010766379621968835563879811515769726367131315058612559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8252614001329039433569 : Int) * (167740981331474271817018278633039443712825655165 : Int) * (239742743804198647010766379621968835563879811515769726367131315058612559 : Int) = (1384301571132797595052021254150308889185651139254779977040942919233885 : Int) * 210600145546320282869601 * 1138378813472703029817944838047945197513360746159 := rfl
  have hBridge23 : ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH3) = N3.frac (1384301571132797595052021254150308889185651139254779977040942919233885) (239742743804198647010766379621968835563879811515769726367131315058612559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (239742743804198647010766379621968835563879811515769726367131315058612559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1198713719020993235053831898109844177819399057578848631835656575293062795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 239742743804198647010766379621968835563879811515769726367131315058612559 + (1384301571132797595052021254150308889185651139254779977040942919233885 : Int) * 5) * (1198713719020993235053831898109844177819399057578848631835656575293062795 : Int) = (246664251659862634986026485892720380009808067212043626252336029654781984 : Int) * 5 * 239742743804198647010766379621968835563879811515769726367131315058612559 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH3)) = N3.frac (246664251659862634986026485892720380009808067212043626252336029654781984) (1198713719020993235053831898109844177819399057578848631835656575293062795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1198713719020993235053831898109844177819399057578848631835656575293062795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1198713719020993235053831898109844177819399057578848631835656575293062795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (246664251659862634986026485892720380009808067212043626252336029654781984 : Int) * 1198713719020993235053831898109844177819399057578848631835656575293062795 = (246664251659862634986026485892720380009808067212043626252336029654781984 : Int) * 1198713719020993235053831898109844177819399057578848631835656575293062795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH3)) = q11EdgeS000G034082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082E2LogY ^ 2) 2 3 q11EdgeS000G034082E2LogH3 q11EdgeS000G034082E2LogH2 q11EdgeS000G034082E2LogH3_exact hBridge32
theorem q11EdgeS000G034082E2LogH1_exact : hsum (q11EdgeS000G034082E2LogY ^ 2) 1 5 = q11EdgeS000G034082E2LogH1 := by
  have hBridge1 : q11EdgeS000G034082E2LogY = N3.frac (-90843899087) (458911914801) := rfl
  have hInt2 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90843899087 : Int) * (-90843899087 : Int) * (210600145546320282869601 : Int) = (8252614001329039433569 : Int) * 458911914801 * 458911914801 := rfl
  have hBridge6 : (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) = N3.frac (8252614001329039433569) (210600145546320282869601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E2LogY ^ 2) = (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) := pow_two q11EdgeS000G034082E2LogY
  have hBridge8 : (q11EdgeS000G034082E2LogY ^ 2) = N3.frac (8252614001329039433569) (210600145546320282869601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082E2LogH1 = N3.frac (86185386088272882604062489558514868391923100179115695236459014518521746744316406947804509219161) (252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082E2LogH2 = N3.frac (246664251659862634986026485892720380009808067212043626252336029654781984) (1198713719020993235053831898109844177819399057578848631835656575293062795) := rfl
  have hInt19 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1198713719020993235053831898109844177819399057578848631835656575293062795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8252614001329039433569 : Int) * (246664251659862634986026485892720380009808067212043626252336029654781984 : Int) * (252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795 : Int) = (2035624856875532136870317086303243149195154855935789942932696993082790383221617834627546020896 : Int) * 210600145546320282869601 * 1198713719020993235053831898109844177819399057578848631835656575293062795 := rfl
  have hBridge23 : ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH2) = N3.frac (2035624856875532136870317086303243149195154855935789942932696993082790383221617834627546020896) (252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795 + (2035624856875532136870317086303243149195154855935789942932696993082790383221617834627546020896 : Int) * 3) * (252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795 : Int) = (86185386088272882604062489558514868391923100179115695236459014518521746744316406947804509219161 : Int) * 3 * 252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH2)) = N3.frac (86185386088272882604062489558514868391923100179115695236459014518521746744316406947804509219161) (252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86185386088272882604062489558514868391923100179115695236459014518521746744316406947804509219161 : Int) * 252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795 = (86185386088272882604062489558514868391923100179115695236459014518521746744316406947804509219161 : Int) * 252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH2)) = q11EdgeS000G034082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082E2LogY ^ 2) 1 4 q11EdgeS000G034082E2LogH2 q11EdgeS000G034082E2LogH1 q11EdgeS000G034082E2LogH2_exact hBridge32
theorem q11EdgeS000G034082E2LogH0_exact : hsum (q11EdgeS000G034082E2LogY ^ 2) 0 6 = q11EdgeS000G034082E2LogH0 := by
  have hBridge1 : q11EdgeS000G034082E2LogY = N3.frac (-90843899087) (458911914801) := rfl
  have hInt2 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90843899087 : Int) * (-90843899087 : Int) * (210600145546320282869601 : Int) = (8252614001329039433569 : Int) * 458911914801 * 458911914801 := rfl
  have hBridge6 : (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) = N3.frac (8252614001329039433569) (210600145546320282869601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E2LogY ^ 2) = (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) := pow_two q11EdgeS000G034082E2LogY
  have hBridge8 : (q11EdgeS000G034082E2LogY ^ 2) = N3.frac (8252614001329039433569) (210600145546320282869601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082E2LogH0 = N3.frac (53877110613003175564565946952894270237829185003750771683618596369228071305770681106152615812865293257172449028634742404) (53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082E2LogH1 = N3.frac (86185386088272882604062489558514868391923100179115695236459014518521746744316406947804509219161) (252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795) := rfl
  have hInt19 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8252614001329039433569 : Int) * (86185386088272882604062489558514868391923100179115695236459014518521746744316406947804509219161 : Int) * (53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795 : Int) = (711254723942029803507326322735059666920470641030038753084793339682136946659580089959423509405200537934777773921415609 : Int) * 210600145546320282869601 * 252449283694192051401576517416634875728183835969539715880578952576316869083284367339530889594795 := rfl
  have hBridge23 : ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH1) = N3.frac (711254723942029803507326322735059666920470641030038753084793339682136946659580089959423509405200537934777773921415609) (53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795 + (711254723942029803507326322735059666920470641030038753084793339682136946659580089959423509405200537934777773921415609 : Int) * 1) * (53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795 : Int) = (53877110613003175564565946952894270237829185003750771683618596369228071305770681106152615812865293257172449028634742404 : Int) * 1 * 53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH1)) = N3.frac (53877110613003175564565946952894270237829185003750771683618596369228071305770681106152615812865293257172449028634742404) (53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53877110613003175564565946952894270237829185003750771683618596369228071305770681106152615812865293257172449028634742404 : Int) * 53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795 = (53877110613003175564565946952894270237829185003750771683618596369228071305770681106152615812865293257172449028634742404 : Int) * 53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082E2LogY ^ 2) * q11EdgeS000G034082E2LogH1)) = q11EdgeS000G034082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082E2LogY ^ 2) 0 5 q11EdgeS000G034082E2LogH1 q11EdgeS000G034082E2LogH0 q11EdgeS000G034082E2LogH1_exact hBridge32
theorem q11EdgeS000G034082E2LogP0_exact : (q11EdgeS000G034082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G034082E2LogP0 := by
  have hBridge1 : q11EdgeS000G034082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G034082E2LogP1_exact : (q11EdgeS000G034082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G034082E2LogP1 := by
  have hBridge1 : q11EdgeS000G034082E2LogP1 = N3.frac (8252614001329039433569) (210600145546320282869601) := rfl
  have hBridge2 : q11EdgeS000G034082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082E2LogY = N3.frac (-90843899087) (458911914801) := rfl
  have hInt4 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90843899087 : Int) * (-90843899087 : Int) * (210600145546320282869601 : Int) = (8252614001329039433569 : Int) * 458911914801 * 458911914801 := rfl
  have hBridge8 : (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) = N3.frac (8252614001329039433569) (210600145546320282869601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E2LogY ^ 2) = (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) := pow_two q11EdgeS000G034082E2LogY
  have hBridge10 : (q11EdgeS000G034082E2LogY ^ 2) = N3.frac (8252614001329039433569) (210600145546320282869601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8252614001329039433569 : Int) * (210600145546320282869601 : Int) = (8252614001329039433569 : Int) * 1 * 210600145546320282869601 := rfl
  have hBridge15 : (q11EdgeS000G034082E2LogP0 * (q11EdgeS000G034082E2LogY ^ 2)) = N3.frac (8252614001329039433569) (210600145546320282869601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8252614001329039433569 : Int) * 210600145546320282869601 = (8252614001329039433569 : Int) * 210600145546320282869601 := rfl
  have hBridge19 : (q11EdgeS000G034082E2LogP0 * (q11EdgeS000G034082E2LogY ^ 2)) = q11EdgeS000G034082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E2LogY ^ 2) 0 q11EdgeS000G034082E2LogP0 q11EdgeS000G034082E2LogP1 q11EdgeS000G034082E2LogP0_exact hBridge19
theorem q11EdgeS000G034082E2LogP2_exact : (q11EdgeS000G034082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G034082E2LogP2 := by
  have hBridge1 : q11EdgeS000G034082E2LogP2 = N3.frac (68105637854932098873813544547981408364077761) (44352421304131286876023824859010851851169899201) := rfl
  have hBridge2 : q11EdgeS000G034082E2LogP1 = N3.frac (8252614001329039433569) (210600145546320282869601) := rfl
  have hBridge3 : q11EdgeS000G034082E2LogY = N3.frac (-90843899087) (458911914801) := rfl
  have hInt4 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90843899087 : Int) * (-90843899087 : Int) * (210600145546320282869601 : Int) = (8252614001329039433569 : Int) * 458911914801 * 458911914801 := rfl
  have hBridge8 : (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) = N3.frac (8252614001329039433569) (210600145546320282869601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E2LogY ^ 2) = (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) := pow_two q11EdgeS000G034082E2LogY
  have hBridge10 : (q11EdgeS000G034082E2LogY ^ 2) = N3.frac (8252614001329039433569) (210600145546320282869601) := hBridge9.trans hBridge8
  have hInt11 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44352421304131286876023824859010851851169899201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8252614001329039433569 : Int) * (8252614001329039433569 : Int) * (44352421304131286876023824859010851851169899201 : Int) = (68105637854932098873813544547981408364077761 : Int) * 210600145546320282869601 * 210600145546320282869601 := rfl
  have hBridge15 : (q11EdgeS000G034082E2LogP1 * (q11EdgeS000G034082E2LogY ^ 2)) = N3.frac (68105637854932098873813544547981408364077761) (44352421304131286876023824859010851851169899201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44352421304131286876023824859010851851169899201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44352421304131286876023824859010851851169899201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68105637854932098873813544547981408364077761 : Int) * 44352421304131286876023824859010851851169899201 = (68105637854932098873813544547981408364077761 : Int) * 44352421304131286876023824859010851851169899201 := rfl
  have hBridge19 : (q11EdgeS000G034082E2LogP1 * (q11EdgeS000G034082E2LogY ^ 2)) = q11EdgeS000G034082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E2LogY ^ 2) 1 q11EdgeS000G034082E2LogP1 q11EdgeS000G034082E2LogP2 q11EdgeS000G034082E2LogP1_exact hBridge19
theorem q11EdgeS000G034082E2LogP3_exact : (q11EdgeS000G034082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G034082E2LogP3 := by
  have hBridge1 : q11EdgeS000G034082E2LogP3 = N3.frac (562049540531057686572992292006504498458074586631790786406509759009) (9340626381981765467951936868388396190800512136978041287031090197088801) := rfl
  have hBridge2 : q11EdgeS000G034082E2LogP2 = N3.frac (68105637854932098873813544547981408364077761) (44352421304131286876023824859010851851169899201) := rfl
  have hBridge3 : q11EdgeS000G034082E2LogY = N3.frac (-90843899087) (458911914801) := rfl
  have hInt4 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90843899087 : Int) * (-90843899087 : Int) * (210600145546320282869601 : Int) = (8252614001329039433569 : Int) * 458911914801 * 458911914801 := rfl
  have hBridge8 : (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) = N3.frac (8252614001329039433569) (210600145546320282869601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E2LogY ^ 2) = (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) := pow_two q11EdgeS000G034082E2LogY
  have hBridge10 : (q11EdgeS000G034082E2LogY ^ 2) = N3.frac (8252614001329039433569) (210600145546320282869601) := hBridge9.trans hBridge8
  have hInt11 : (44352421304131286876023824859010851851169899201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9340626381981765467951936868388396190800512136978041287031090197088801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68105637854932098873813544547981408364077761 : Int) * (8252614001329039433569 : Int) * (9340626381981765467951936868388396190800512136978041287031090197088801 : Int) = (562049540531057686572992292006504498458074586631790786406509759009 : Int) * 44352421304131286876023824859010851851169899201 * 210600145546320282869601 := rfl
  have hBridge15 : (q11EdgeS000G034082E2LogP2 * (q11EdgeS000G034082E2LogY ^ 2)) = N3.frac (562049540531057686572992292006504498458074586631790786406509759009) (9340626381981765467951936868388396190800512136978041287031090197088801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9340626381981765467951936868388396190800512136978041287031090197088801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9340626381981765467951936868388396190800512136978041287031090197088801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (562049540531057686572992292006504498458074586631790786406509759009 : Int) * 9340626381981765467951936868388396190800512136978041287031090197088801 = (562049540531057686572992292006504498458074586631790786406509759009 : Int) * 9340626381981765467951936868388396190800512136978041287031090197088801 := rfl
  have hBridge19 : (q11EdgeS000G034082E2LogP2 * (q11EdgeS000G034082E2LogY ^ 2)) = q11EdgeS000G034082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E2LogY ^ 2) 2 q11EdgeS000G034082E2LogP2 q11EdgeS000G034082E2LogP3 q11EdgeS000G034082E2LogP2_exact hBridge19
theorem q11EdgeS000G034082E2LogP4_exact : (q11EdgeS000G034082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G034082E2LogP4 := by
  have hBridge1 : q11EdgeS000G034082E2LogP4 = N3.frac (4638377907627160102005001826120400327579812531776099371480841174668120321087592054773121) (1967137275539158842090206629220531499180653267295114669199316513581689888960657407840500438401) := rfl
  have hBridge2 : q11EdgeS000G034082E2LogP3 = N3.frac (562049540531057686572992292006504498458074586631790786406509759009) (9340626381981765467951936868388396190800512136978041287031090197088801) := rfl
  have hBridge3 : q11EdgeS000G034082E2LogY = N3.frac (-90843899087) (458911914801) := rfl
  have hInt4 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90843899087 : Int) * (-90843899087 : Int) * (210600145546320282869601 : Int) = (8252614001329039433569 : Int) * 458911914801 * 458911914801 := rfl
  have hBridge8 : (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) = N3.frac (8252614001329039433569) (210600145546320282869601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E2LogY ^ 2) = (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) := pow_two q11EdgeS000G034082E2LogY
  have hBridge10 : (q11EdgeS000G034082E2LogY ^ 2) = N3.frac (8252614001329039433569) (210600145546320282869601) := hBridge9.trans hBridge8
  have hInt11 : (9340626381981765467951936868388396190800512136978041287031090197088801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1967137275539158842090206629220531499180653267295114669199316513581689888960657407840500438401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (562049540531057686572992292006504498458074586631790786406509759009 : Int) * (8252614001329039433569 : Int) * (1967137275539158842090206629220531499180653267295114669199316513581689888960657407840500438401 : Int) = (4638377907627160102005001826120400327579812531776099371480841174668120321087592054773121 : Int) * 9340626381981765467951936868388396190800512136978041287031090197088801 * 210600145546320282869601 := rfl
  have hBridge15 : (q11EdgeS000G034082E2LogP3 * (q11EdgeS000G034082E2LogY ^ 2)) = N3.frac (4638377907627160102005001826120400327579812531776099371480841174668120321087592054773121) (1967137275539158842090206629220531499180653267295114669199316513581689888960657407840500438401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1967137275539158842090206629220531499180653267295114669199316513581689888960657407840500438401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1967137275539158842090206629220531499180653267295114669199316513581689888960657407840500438401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4638377907627160102005001826120400327579812531776099371480841174668120321087592054773121 : Int) * 1967137275539158842090206629220531499180653267295114669199316513581689888960657407840500438401 = (4638377907627160102005001826120400327579812531776099371480841174668120321087592054773121 : Int) * 1967137275539158842090206629220531499180653267295114669199316513581689888960657407840500438401 := rfl
  have hBridge19 : (q11EdgeS000G034082E2LogP3 * (q11EdgeS000G034082E2LogY ^ 2)) = q11EdgeS000G034082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E2LogY ^ 2) 3 q11EdgeS000G034082E2LogP3 q11EdgeS000G034082E2LogP4 q11EdgeS000G034082E2LogP3_exact hBridge19
theorem q11EdgeS000G034082E2LogP5_exact : (q11EdgeS000G034082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G034082E2LogP5 := by
  have hBridge1 : q11EdgeS000G034082E2LogP5 = N3.frac (38278742463939195385079670407075585317181614497273078634344905532047729183008528640609616938803813556646298849) (414279396538138798138119121793448394059028943086135581276886776853604683317748839087219680286702021188864970815948001) := rfl
  have hBridge2 : q11EdgeS000G034082E2LogP4 = N3.frac (4638377907627160102005001826120400327579812531776099371480841174668120321087592054773121) (1967137275539158842090206629220531499180653267295114669199316513581689888960657407840500438401) := rfl
  have hBridge3 : q11EdgeS000G034082E2LogY = N3.frac (-90843899087) (458911914801) := rfl
  have hInt4 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90843899087 : Int) * (-90843899087 : Int) * (210600145546320282869601 : Int) = (8252614001329039433569 : Int) * 458911914801 * 458911914801 := rfl
  have hBridge8 : (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) = N3.frac (8252614001329039433569) (210600145546320282869601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E2LogY ^ 2) = (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) := pow_two q11EdgeS000G034082E2LogY
  have hBridge10 : (q11EdgeS000G034082E2LogY ^ 2) = N3.frac (8252614001329039433569) (210600145546320282869601) := hBridge9.trans hBridge8
  have hInt11 : (1967137275539158842090206629220531499180653267295114669199316513581689888960657407840500438401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (414279396538138798138119121793448394059028943086135581276886776853604683317748839087219680286702021188864970815948001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4638377907627160102005001826120400327579812531776099371480841174668120321087592054773121 : Int) * (8252614001329039433569 : Int) * (414279396538138798138119121793448394059028943086135581276886776853604683317748839087219680286702021188864970815948001 : Int) = (38278742463939195385079670407075585317181614497273078634344905532047729183008528640609616938803813556646298849 : Int) * 1967137275539158842090206629220531499180653267295114669199316513581689888960657407840500438401 * 210600145546320282869601 := rfl
  have hBridge15 : (q11EdgeS000G034082E2LogP4 * (q11EdgeS000G034082E2LogY ^ 2)) = N3.frac (38278742463939195385079670407075585317181614497273078634344905532047729183008528640609616938803813556646298849) (414279396538138798138119121793448394059028943086135581276886776853604683317748839087219680286702021188864970815948001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (414279396538138798138119121793448394059028943086135581276886776853604683317748839087219680286702021188864970815948001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (414279396538138798138119121793448394059028943086135581276886776853604683317748839087219680286702021188864970815948001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38278742463939195385079670407075585317181614497273078634344905532047729183008528640609616938803813556646298849 : Int) * 414279396538138798138119121793448394059028943086135581276886776853604683317748839087219680286702021188864970815948001 = (38278742463939195385079670407075585317181614497273078634344905532047729183008528640609616938803813556646298849 : Int) * 414279396538138798138119121793448394059028943086135581276886776853604683317748839087219680286702021188864970815948001 := rfl
  have hBridge19 : (q11EdgeS000G034082E2LogP4 * (q11EdgeS000G034082E2LogY ^ 2)) = q11EdgeS000G034082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E2LogY ^ 2) 4 q11EdgeS000G034082E2LogP4 q11EdgeS000G034082E2LogP5 q11EdgeS000G034082E2LogP4_exact hBridge19
theorem q11EdgeS000G034082E2LogP6_exact : (q11EdgeS000G034082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G034082E2LogP6 := by
  have hBridge1 : q11EdgeS000G034082E2LogP6 = N3.frac (315899686011173057185651254759861578438524379902514956695852379345757087841598274148954259327621413878170927035183566317555256662081) (87247301207773766021777206539893242406344232798617234661676809344021081706091387930694859908333273783434245502126467767008794490175479617601) := rfl
  have hBridge2 : q11EdgeS000G034082E2LogP5 = N3.frac (38278742463939195385079670407075585317181614497273078634344905532047729183008528640609616938803813556646298849) (414279396538138798138119121793448394059028943086135581276886776853604683317748839087219680286702021188864970815948001) := rfl
  have hBridge3 : q11EdgeS000G034082E2LogY = N3.frac (-90843899087) (458911914801) := rfl
  have hInt4 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90843899087 : Int) * (-90843899087 : Int) * (210600145546320282869601 : Int) = (8252614001329039433569 : Int) * 458911914801 * 458911914801 := rfl
  have hBridge8 : (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) = N3.frac (8252614001329039433569) (210600145546320282869601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E2LogY ^ 2) = (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) := pow_two q11EdgeS000G034082E2LogY
  have hBridge10 : (q11EdgeS000G034082E2LogY ^ 2) = N3.frac (8252614001329039433569) (210600145546320282869601) := hBridge9.trans hBridge8
  have hInt11 : (414279396538138798138119121793448394059028943086135581276886776853604683317748839087219680286702021188864970815948001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (87247301207773766021777206539893242406344232798617234661676809344021081706091387930694859908333273783434245502126467767008794490175479617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38278742463939195385079670407075585317181614497273078634344905532047729183008528640609616938803813556646298849 : Int) * (8252614001329039433569 : Int) * (87247301207773766021777206539893242406344232798617234661676809344021081706091387930694859908333273783434245502126467767008794490175479617601 : Int) = (315899686011173057185651254759861578438524379902514956695852379345757087841598274148954259327621413878170927035183566317555256662081 : Int) * 414279396538138798138119121793448394059028943086135581276886776853604683317748839087219680286702021188864970815948001 * 210600145546320282869601 := rfl
  have hBridge15 : (q11EdgeS000G034082E2LogP5 * (q11EdgeS000G034082E2LogY ^ 2)) = N3.frac (315899686011173057185651254759861578438524379902514956695852379345757087841598274148954259327621413878170927035183566317555256662081) (87247301207773766021777206539893242406344232798617234661676809344021081706091387930694859908333273783434245502126467767008794490175479617601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87247301207773766021777206539893242406344232798617234661676809344021081706091387930694859908333273783434245502126467767008794490175479617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (87247301207773766021777206539893242406344232798617234661676809344021081706091387930694859908333273783434245502126467767008794490175479617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (315899686011173057185651254759861578438524379902514956695852379345757087841598274148954259327621413878170927035183566317555256662081 : Int) * 87247301207773766021777206539893242406344232798617234661676809344021081706091387930694859908333273783434245502126467767008794490175479617601 = (315899686011173057185651254759861578438524379902514956695852379345757087841598274148954259327621413878170927035183566317555256662081 : Int) * 87247301207773766021777206539893242406344232798617234661676809344021081706091387930694859908333273783434245502126467767008794490175479617601 := rfl
  have hBridge19 : (q11EdgeS000G034082E2LogP5 * (q11EdgeS000G034082E2LogY ^ 2)) = q11EdgeS000G034082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E2LogY ^ 2) 5 q11EdgeS000G034082E2LogP5 q11EdgeS000G034082E2LogP6 q11EdgeS000G034082E2LogP5_exact hBridge19
def q11EdgeS000G034082E2LogPositive : QI := ⟨((-1965377937337 : Rat) / 1099511627776), ((-1965377934053 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G034082E2LogPositive_exact : logPos q11EdgeS000G034082E2LogArgument q11EdgeS000G034082E2LogK = q11EdgeS000G034082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G034082E2LogArgument q11EdgeS000G034082E2LogK q11EdgeS000G034082E2LogDown q11EdgeS000G034082E2LogUp q11EdgeS000G034082E2LogY q11EdgeS000G034082E2LogH0 q11EdgeS000G034082E2LogP6 q11EdgeS000G034082E2LogPositive
    q11EdgeS000G034082E2LogDown_exact q11EdgeS000G034082E2LogUp_exact q11EdgeS000G034082E2LogY_exact q11EdgeS000G034082E2LogH0_exact q11EdgeS000G034082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082E2LogDown = N3.frac (184034007857) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G034082E2LogUp = N3.frac (736136031429) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082E2LogY = N3.frac (-90843899087) (458911914801) := rfl
  have hBridge7 : q11EdgeS000G034082E2LogH0 = N3.frac (53877110613003175564565946952894270237829185003750771683618596369228071305770681106152615812865293257172449028634742404) (53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795) := rfl
  have hBridge8 : q11EdgeS000G034082E2LogP6 = N3.frac (315899686011173057185651254759861578438524379902514956695852379345757087841598274148954259327621413878170927035183566317555256662081) (87247301207773766021777206539893242406344232798617234661676809344021081706091387930694859908333273783434245502126467767008794490175479617601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (184034007857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184034007856 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G034082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458911914801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458911914800 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-90843899087 : Int) * 1 < (0 : Int) * 458911914801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90843899086 rfl
  have hBridge16 : q11EdgeS000G034082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G034082E2LogY) = N3.frac (90843899087) (458911914801) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-90843899087) (458911914801))
  have hInt18 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24398444728083072631378376014194204572582278494773342001173403667345499514324332127636554787721687007474358604512648995826310392795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-90843899087 : Int) * (53877110613003175564565946952894270237829185003750771683618596369228071305770681106152615812865293257172449028634742404 : Int) * (24398444728083072631378376014194204572582278494773342001173403667345499514324332127636554787721687007474358604512648995826310392795 : Int) = (-4894406799626797190997973137945322228065861972424188819325024859562739501789072075170585765725015176979235498513945712331215785148 : Int) * 458911914801 * 53165855889061145761058620630159210570908714362720732930533803029545934359111101016193192303460092719237671254713326795 := rfl
  have hBridge22 : (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogH0) = N3.frac (-4894406799626797190997973137945322228065861972424188819325024859562739501789072075170585765725015176979235498513945712331215785148) (24398444728083072631378376014194204572582278494773342001173403667345499514324332127636554787721687007474358604512648995826310392795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24398444728083072631378376014194204572582278494773342001173403667345499514324332127636554787721687007474358604512648995826310392795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24398444728083072631378376014194204572582278494773342001173403667345499514324332127636554787721687007474358604512648995826310392795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4894406799626797190997973137945322228065861972424188819325024859562739501789072075170585765725015176979235498513945712331215785148 : Int) * (24398444728083072631378376014194204572582278494773342001173403667345499514324332127636554787721687007474358604512648995826310392795 : Int) = (-9788813599253594381995946275890644456131723944848377638650049719125479003578144150341171531450030353958470997027891424662431570296 : Int) * 1 * 24398444728083072631378376014194204572582278494773342001173403667345499514324332127636554787721687007474358604512648995826310392795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogH0)) = N3.frac (-9788813599253594381995946275890644456131723944848377638650049719125479003578144150341171531450030353958470997027891424662431570296) (24398444728083072631378376014194204572582278494773342001173403667345499514324332127636554787721687007474358604512648995826310392795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (87247301207773766021777206539893242406344232798617234661676809344021081706091387930694859908333273783434245502126467767008794490175479617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40038826058479058911468730118239267666815884783956742183669651989480923346653670740770879242981670008416783397057579040220612615693127933811822172012401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (90843899087 : Int) * (315899686011173057185651254759861578438524379902514956695852379345757087841598274148954259327621413878170927035183566317555256662081 : Int) * (40038826058479058911468730118239267666815884783956742183669651989480923346653670740770879242981670008416783397057579040220612615693127933811822172012401 : Int) = (28697559197613990761466582811779793649757843801053319623586188500734799969497148257580961540937268194088821007721455997072761932756470823420047 : Int) * 458911914801 * 87247301207773766021777206539893242406344232798617234661676809344021081706091387930694859908333273783434245502126467767008794490175479617601 := rfl
  have hBridge32 : ((-q11EdgeS000G034082E2LogY) * q11EdgeS000G034082E2LogP6) = N3.frac (28697559197613990761466582811779793649757843801053319623586188500734799969497148257580961540937268194088821007721455997072761932756470823420047) (40038826058479058911468730118239267666815884783956742183669651989480923346653670740770879242981670008416783397057579040220612615693127933811822172012401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (458911914801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-90843899087 : Int) * (-90843899087 : Int) * (210600145546320282869601 : Int) = (8252614001329039433569 : Int) * 458911914801 * 458911914801 := rfl
  have hBridge37 : (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) = N3.frac (8252614001329039433569) (210600145546320282869601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G034082E2LogY ^ 2) = (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogY) := pow_two q11EdgeS000G034082E2LogY
  have hBridge39 : (q11EdgeS000G034082E2LogY ^ 2) = N3.frac (8252614001329039433569) (210600145546320282869601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 210600145546320282869601 - (8252614001329039433569 : Int) * 1) * (210600145546320282869601 : Int) = (202347531544991243436032 : Int) * 1 * 210600145546320282869601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G034082E2LogY ^ 2)) = N3.frac (202347531544991243436032) (210600145546320282869601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (40038826058479058911468730118239267666815884783956742183669651989480923346653670740770879242981670008416783397057579040220612615693127933811822172012401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (210600145546320282869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (38469857643619596156751020199258585890959965647279033065352670535612865454661700607003173835769301143321147586171456610279766721994679370127036888645632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (202347531544991243436032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (28697559197613990761466582811779793649757843801053319623586188500734799969497148257580961540937268194088821007721455997072761932756470823420047 : Int) * 210600145546320282869601 * (38469857643619596156751020199258585890959965647279033065352670535612865454661700607003173835769301143321147586171456610279766721994679370127036888645632 : Int) = (28697559197613990761466582811779793649757843801053319623586188500734799969497148257580961540937268194088821007721455997072761932756470823420047 : Int) * 40038826058479058911468730118239267666815884783956742183669651989480923346653670740770879242981670008416783397057579040220612615693127933811822172012401 * (202347531544991243436032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G034082E2LogY) * q11EdgeS000G034082E2LogP6) / ((1 : Rat) - (q11EdgeS000G034082E2LogY ^ 2))) = N3.frac (28697559197613990761466582811779793649757843801053319623586188500734799969497148257580961540937268194088821007721455997072761932756470823420047) (38469857643619596156751020199258585890959965647279033065352670535612865454661700607003173835769301143321147586171456610279766721994679370127036888645632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38469857643619596156751020199258585890959965647279033065352670535612865454661700607003173835769301143321147586171456610279766721994679370127036888645632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (19234928821809798078375510099629292945479982823639516532676335267806432727330850303501586917884650571660573793085728305139883360997339685063518444322816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (28697559197613990761466582811779793649757843801053319623586188500734799969497148257580961540937268194088821007721455997072761932756470823420047 : Int) * (19234928821809798078375510099629292945479982823639516532676335267806432727330850303501586917884650571660573793085728305139883360997339685063518444322816 : Int) = (28697559197613990761466582811779793649757843801053319623586188500734799969497148257580961540937268194088821007721455997072761932756470823420047 : Int) * 1 * 38469857643619596156751020199258585890959965647279033065352670535612865454661700607003173835769301143321147586171456610279766721994679370127036888645632 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G034082E2LogY) * q11EdgeS000G034082E2LogP6) / ((1 : Rat) - (q11EdgeS000G034082E2LogY ^ 2)))) = N3.frac (28697559197613990761466582811779793649757843801053319623586188500734799969497148257580961540937268194088821007721455997072761932756470823420047) (19234928821809798078375510099629292945479982823639516532676335267806432727330850303501586917884650571660573793085728305139883360997339685063518444322816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS000G034082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS000G034082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS000G034082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS000G034082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((736136031429 : Int) * 274877906944 - (184034007857 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G034082E2LogUp - q11EdgeS000G034082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (736136031428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (184034007857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (736136031428 : Int) = (1 : Int) * 1099511627776 * (184034007857 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G034082E2LogUp - q11EdgeS000G034082E2LogDown) / q11EdgeS000G034082E2LogDown) = N3.frac (1) (736136031428) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (24398444728083072631378376014194204572582278494773342001173403667345499514324332127636554787721687007474358604512648995826310392795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19234928821809798078375510099629292945479982823639516532676335267806432727330850303501586917884650571660573793085728305139883360997339685063518444322816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9788813599253594381995946275890644456131723944848377638650049719125479003578144150341171531450030353958470997027891424662431570296 : Int) * 19234928821809798078375510099629292945479982823639516532676335267806432727330850303501586917884650571660573793085728305139883360997339685063518444322816 - (28697559197613990761466582811779793649757843801053319623586188500734799969497148257580961540937268194088821007721455997072761932756470823420047 : Int) * 24398444728083072631378376014194204572582278494773342001173403667345499514324332127636554787721687007474358604512648995826310392795) * (1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880 : Int) = (-424444773413295604717292383317800821603548333265485567443987514575891951656177953031729716178138982428966898455559201623983383198516234105706241085382329 : Int) * 24398444728083072631378376014194204572582278494773342001173403667345499514324332127636554787721687007474358604512648995826310392795 * 19234928821809798078375510099629292945479982823639516532676335267806432727330850303501586917884650571660573793085728305139883360997339685063518444322816 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082E2LogY) * q11EdgeS000G034082E2LogP6) / ((1 : Rat) - (q11EdgeS000G034082E2LogY ^ 2))))) = N3.frac (-424444773413295604717292383317800821603548333265485567443987514575891951656177953031729716178138982428966898455559201623983383198516234105706241085382329) (1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G034082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (100891216773942841940942102001153098297252564935700741700858921025214557648009945554026344345441415924199252950641160658139570699200981395577765888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-424444773413295604717292383317800821603548333265485567443987514575891951656177953031729716178138982428966898455559201623983383198516234105706241085382329 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880) * (100891216773942841940942102001153098297252564935700741700858921025214557648009945554026344345441415924199252950641160658139570699200981395577765888000000000000000000000 : Int) = (-180343132813954519966559514516578793629910667871218964225059724850601818805196503458773376727104658788419827224924233709278140108236209005947195184714523898924504581993 : Int) * 1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082E2LogY) * q11EdgeS000G034082E2LogP6) / ((1 : Rat) - (q11EdgeS000G034082E2LogY ^ 2))))) + ((q11EdgeS000G034082E2LogK : Rat) * L2.hi)) = N3.frac (-180343132813954519966559514516578793629910667871218964225059724850601818805196503458773376727104658788419827224924233709278140108236209005947195184714523898924504581993) (100891216773942841940942102001153098297252564935700741700858921025214557648009945554026344345441415924199252950641160658139570699200981395577765888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (24398444728083072631378376014194204572582278494773342001173403667345499514324332127636554787721687007474358604512648995826310392795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19234928821809798078375510099629292945479982823639516532676335267806432727330850303501586917884650571660573793085728305139883360997339685063518444322816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9788813599253594381995946275890644456131723944848377638650049719125479003578144150341171531450030353958470997027891424662431570296 : Int) * 19234928821809798078375510099629292945479982823639516532676335267806432727330850303501586917884650571660573793085728305139883360997339685063518444322816 + (28697559197613990761466582811779793649757843801053319623586188500734799969497148257580961540937268194088821007721455997072761932756470823420047 : Int) * 24398444728083072631378376014194204572582278494773342001173403667345499514324332127636554787721687007474358604512648995826310392795) * (1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880 : Int) = (-424444770256564092979753399556476712307771031792122749328122355981411216575349956387043407844233212925867397105788890774623223520512421502494450509177159 : Int) * 24398444728083072631378376014194204572582278494773342001173403667345499514324332127636554787721687007474358604512648995826310392795 * 19234928821809798078375510099629292945479982823639516532676335267806432727330850303501586917884650571660573793085728305139883360997339685063518444322816 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082E2LogY) * q11EdgeS000G034082E2LogP6) / ((1 : Rat) - (q11EdgeS000G034082E2LogY ^ 2))))) = N3.frac (-424444770256564092979753399556476712307771031792122749328122355981411216575349956387043407844233212925867397105788890774623223520512421502494450509177159) (1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (736136031428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-424444770256564092979753399556476712307771031792122749328122355981411216575349956387043407844233212925867397105788890774623223520512421502494450509177159 : Int) * 736136031428 + (1 : Int) * 1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880) * (1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880 : Int) = (-424444770255126965818422468223133222638524564037627098433435970461488981662761311126972913352458477832097657201143627079560942028552633018379258202448199 : Int) * 1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880 * 736136031428 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082E2LogY) * q11EdgeS000G034082E2LogP6) / ((1 : Rat) - (q11EdgeS000G034082E2LogY ^ 2))))) + ((q11EdgeS000G034082E2LogUp - q11EdgeS000G034082E2LogDown) / q11EdgeS000G034082E2LogDown)) = N3.frac (-424444770255126965818422468223133222638524564037627098433435970461488981662761311126972913352458477832097657201143627079560942028552633018379258202448199) (1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G034082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (100891216773942841940942102001153098297252564935700741700858921025214557648009945554026344345441415924199252950641160658139570699200981395577765888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-424444770255126965818422468223133222638524564037627098433435970461488981662761311126972913352458477832097657201143627079560942028552633018379258202448199 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880) * (100891216773942841940942102001153098297252564935700741700858921025214557648009945554026344345441415924199252950641160658139570699200981395577765888000000000000000000000 : Int) = (-180343132512768088186604055182675797876274777355050590045738975355572053026463150913586808426315121536923091097511162448129200566686237310915803082220871806433642018967 : Int) * 1057921085199538894310653055479611112001399055300173409297198439729353800003196766692587280483655781441331558619715056782693584854853682678493514437754880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082E2LogY) * q11EdgeS000G034082E2LogP6) / ((1 : Rat) - (q11EdgeS000G034082E2LogY ^ 2))))) + ((q11EdgeS000G034082E2LogUp - q11EdgeS000G034082E2LogDown) / q11EdgeS000G034082E2LogDown)) + ((q11EdgeS000G034082E2LogK : Rat) * L2.lo)) = N3.frac (-180343132512768088186604055182675797876274777355050590045738975355572053026463150913586808426315121536923091097511162448129200566686237310915803082220871806433642018967) (100891216773942841940942102001153098297252564935700741700858921025214557648009945554026344345441415924199252950641160658139570699200981395577765888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (100891216773942841940942102001153098297252564935700741700858921025214557648009945554026344345441415924199252950641160658139570699200981395577765888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1965377937337 : Int) * 100891216773942841940942102001153098297252564935700741700858921025214557648009945554026344345441415924199252950641160658139570699200981395577765888000000000000000000000 ≤ (-180343132813954519966559514516578793629910667871218964225059724850601818805196503458773376727104658788419827224924233709278140108236209005947195184714523898924504581993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97424486560057109063485204415594814908907660318998804467684470382849910334440791491224703906885096578310321988124676313720700814389732089064994280663871318506111762432 rfl
  have hInt115 : (-180343132813954519966559514516578793629910667871218964225059724850601818805196503458773376727104658788419827224924233709278140108236209005947195184714523898924504581993 : Int) * 1099511627776 < ((-1965377937337 : Int)+1) * 100891216773942841940942102001153098297252564935700741700858921025214557648009945554026344345441415924199252950641160658139570699200981395577765888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3466730213885732877456897585558283388344904616701937233174450642364647313569154062801640438556319345888930962516484344418869884811249306512771607336128681493888237567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082E2LogY) * q11EdgeS000G034082E2LogP6) / ((1 : Rat) - (q11EdgeS000G034082E2LogY ^ 2))))) + ((q11EdgeS000G034082E2LogK : Rat) * L2.hi))) = N3.frac (-1965377937337) 1099511627776 := root129_rdn_cert (-1965377937337 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (100891216773942841940942102001153098297252564935700741700858921025214557648009945554026344345441415924199252950641160658139570699200981395577765888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1965377934053 : Int)-1) * 100891216773942841940942102001153098297252564935700741700858921025214557648009945554026344345441415924199252950641160658139570699200981395577765888000000000000000000000 < (-180343132512768088186604055182675797876274777355050590045738975355572053026463150913586808426315121536923091097511162448129200566686237310915803082220871806433642018967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29543688129711157948019898992986956876346916809869195840354537550585852337545843635242707205682049235255403318549938947330659788259592439366024898320674397522763972607 rfl
  have hInt119 : (-180343132512768088186604055182675797876274777355050590045738975355572053026463150913586808426315121536923091097511162448129200566686237310915803082220871806433642018967 : Int) * 1099511627776 ≤ (-1965377934053 : Int) * 100891216773942841940942102001153098297252564935700741700858921025214557648009945554026344345441415924199252950641160658139570699200981395577765888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71347528644231683992922203008166141420905648125831545860504383474628705310464101918783637139759366688943849632091221710808910910941388956211740989679325602477236027392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082E2LogY) * q11EdgeS000G034082E2LogP6) / ((1 : Rat) - (q11EdgeS000G034082E2LogY ^ 2))))) + ((q11EdgeS000G034082E2LogUp - q11EdgeS000G034082E2LogDown) / q11EdgeS000G034082E2LogDown)) + ((q11EdgeS000G034082E2LogK : Rat) * L2.lo))) = N3.frac (-1965377934053) 1099511627776 := root129_rup_cert (-1965377934053 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G034082E2LogPositive.lo = N3.frac (-1965377937337) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G034082E2LogPositive.hi = N3.frac (-1965377934053) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1965377937337 : Int) * 1099511627776 = (-1965377937337 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082E2LogY) * q11EdgeS000G034082E2LogP6) / ((1 : Rat) - (q11EdgeS000G034082E2LogY ^ 2))))) + ((q11EdgeS000G034082E2LogK : Rat) * L2.hi))) = q11EdgeS000G034082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1965377934053 : Int) * 1099511627776 = (-1965377934053 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G034082E2LogY * q11EdgeS000G034082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082E2LogY) * q11EdgeS000G034082E2LogP6) / ((1 : Rat) - (q11EdgeS000G034082E2LogY ^ 2))))) + ((q11EdgeS000G034082E2LogUp - q11EdgeS000G034082E2LogDown) / q11EdgeS000G034082E2LogDown)) + ((q11EdgeS000G034082E2LogK : Rat) * L2.lo))) = q11EdgeS000G034082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G034082E2LogValue : QI := ⟨((-1965377937337 : Rat) / 1099511627776), ((-1965377934053 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G034082E2LogValue_exact : logI q11EdgeS000G034082E2LogArgument = q11EdgeS000G034082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G034082E2LogArgument q11EdgeS000G034082E2LogK q11EdgeS000G034082E2LogPositive q11EdgeS000G034082E2LogValue q11EdgeS000G034082E2LogK_exact q11EdgeS000G034082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082E2LogArgument = N3.frac (261894594647981335194315686683353459867041) (1564689893027194140345171817223076025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564689893027194140345171817223076025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564689893027194140345171817223076024999999 rfl
  have hInt7 : (0 : Int) * 1564689893027194140345171817223076025000000 < (261894594647981335194315686683353459867041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261894594647981335194315686683353459867040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G034082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082E2LogPositive.lo = N3.frac (-1965377937337) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G034082E2LogPositive.hi = N3.frac (-1965377934053) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G034082E2LogValue.lo = N3.frac (-1965377937337) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G034082E2LogValue.hi = N3.frac (-1965377934053) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1965377937337 : Int) * 1099511627776 = (-1965377937337 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G034082E2LogPositive.lo = q11EdgeS000G034082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1965377934053 : Int) * 1099511627776 = (-1965377934053 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G034082E2LogPositive.hi = q11EdgeS000G034082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G034082E2AtanMagnitude : Rat := ((506117176283386442321 : Rat) / 75762777925000000000)
def q11EdgeS000G034082E2AtanReduced : Rat := ((75762777925000000000 : Rat) / 506117176283386442321)
def q11EdgeS000G034082E2AtanRatio : Rat := ((-203066064583386442321 : Rat) / 2100231483058545769284)
def q11EdgeS000G034082E2AtanDown : Rat := ((-106308995469 : Rat) / 1099511627776)
def q11EdgeS000G034082E2AtanUp : Rat := ((-26577248867 : Rat) / 274877906944)
def q11EdgeS000G034082E2AtanIndex : Nat := 1
theorem q11EdgeS000G034082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G034082E2AtanArgument = q11EdgeS000G034082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G034082E2AtanArgument = N3.frac (506117176283386442321) (75762777925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (0 : Int) * 75762777925000000000 ≤ (506117176283386442321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506117176283386442321 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G034082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G034082E2AtanMagnitude = N3.frac (506117176283386442321) (75762777925000000000) := rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (506117176283386442321 : Int) * 75762777925000000000 = (506117176283386442321 : Int) * 75762777925000000000 := rfl
  have hBridge11 : q11EdgeS000G034082E2AtanArgument = q11EdgeS000G034082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G034082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G034082E2AtanMagnitude = q11EdgeS000G034082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G034082E2AtanMagnitude = N3.frac (506117176283386442321) (75762777925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (1 : Int) * 75762777925000000000 < (506117176283386442321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430354398358386442320 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G034082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (506117176283386442321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (506117176283386442321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 75762777925000000000 * (506117176283386442321 : Int) = (75762777925000000000 : Int) * 1 * (506117176283386442321 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G034082E2AtanMagnitude) = N3.frac (75762777925000000000) (506117176283386442321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G034082E2AtanReduced = N3.frac (75762777925000000000) (506117176283386442321) := rfl
  have hInt14 : (506117176283386442321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (506117176283386442321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (75762777925000000000 : Int) * 506117176283386442321 = (75762777925000000000 : Int) * 506117176283386442321 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G034082E2AtanMagnitude) = q11EdgeS000G034082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G034082E2AtanIndex_exact : atIdx q11EdgeS000G034082E2AtanReduced = q11EdgeS000G034082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G034082E2AtanReduced = N3.frac (75762777925000000000) (506117176283386442321) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (506117176283386442321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 506117176283386442320 rfl
  have hInt12 : (1 : Int) * 506117176283386442321 ≤ (75762777925000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99985047116613557679 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS000G034082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (506117176283386442321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 506117176283386442320 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (75762777925000000000 : Int) * 8 < (3 : Int) * 506117176283386442321 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 912249305450159326962 rfl
  have hBridge25 : q11EdgeS000G034082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS000G034082E2AtanIndex]
theorem q11EdgeS000G034082E2AtanRatio_exact : (q11EdgeS000G034082E2AtanReduced - (q11EdgeS000G034082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G034082E2AtanReduced * ((q11EdgeS000G034082E2AtanIndex : Rat) / 4)) = q11EdgeS000G034082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G034082E2AtanReduced = N3.frac (75762777925000000000) (506117176283386442321) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS000G034082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS000G034082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS000G034082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G034082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (506117176283386442321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2024468705133545769284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((75762777925000000000 : Int) * 4 - (1 : Int) * 506117176283386442321) * (2024468705133545769284 : Int) = (-203066064583386442321 : Int) * 506117176283386442321 * 4 := rfl
  have hBridge16 : (q11EdgeS000G034082E2AtanReduced - ((q11EdgeS000G034082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-203066064583386442321) (2024468705133545769284) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (506117176283386442321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (506117176283386442321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75762777925000000000 : Int) * (1 : Int) * (506117176283386442321 : Int) = (18940694481250000000 : Int) * 506117176283386442321 * 4 := rfl
  have hBridge22 : (q11EdgeS000G034082E2AtanReduced * ((q11EdgeS000G034082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (18940694481250000000) (506117176283386442321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (506117176283386442321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (506117176283386442321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 506117176283386442321 + (18940694481250000000 : Int) * 1) * (506117176283386442321 : Int) = (525057870764636442321 : Int) * 1 * 506117176283386442321 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G034082E2AtanReduced * ((q11EdgeS000G034082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (525057870764636442321) (506117176283386442321) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2024468705133545769284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (506117176283386442321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2100231483058545769284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (525057870764636442321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-203066064583386442321 : Int) * 506117176283386442321 * (2100231483058545769284 : Int) = (-203066064583386442321 : Int) * 2024468705133545769284 * (525057870764636442321 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082E2AtanReduced - ((q11EdgeS000G034082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082E2AtanReduced * ((q11EdgeS000G034082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-203066064583386442321) (2100231483058545769284) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G034082E2AtanRatio = N3.frac (-203066064583386442321) (2100231483058545769284) := rfl
  have hInt35 : (2100231483058545769284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2100231483058545769284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-203066064583386442321 : Int) * 2100231483058545769284 = (-203066064583386442321 : Int) * 2100231483058545769284 := rfl
  have hBridge38 : ((q11EdgeS000G034082E2AtanReduced - ((q11EdgeS000G034082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082E2AtanReduced * ((q11EdgeS000G034082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G034082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G034082E2AtanDown_exact : rdn q11EdgeS000G034082E2AtanRatio = q11EdgeS000G034082E2AtanDown := by
  have hBridge1 : q11EdgeS000G034082E2AtanRatio = N3.frac (-203066064583386442321) (2100231483058545769284) := rfl
  have hInt2 : 0 < (2100231483058545769284 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-106308995469 : Int) * 2100231483058545769284 ≤ (-203066064583386442321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176521965729629866100 rfl
  have hInt4 : (-203066064583386442321 : Int) * 1099511627776 < ((-106308995469 : Int)+1) * 2100231483058545769284 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1923709517328915903183 rfl
  have hBridge5 : (rdn q11EdgeS000G034082E2AtanRatio) = N3.frac (-106308995469) 1099511627776 := root129_rdn_cert (-106308995469 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082E2AtanDown = N3.frac (-106308995469) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-106308995469 : Int) * 1099511627776 = (-106308995469 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G034082E2AtanRatio) = q11EdgeS000G034082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G034082E2AtanUp_exact : rup q11EdgeS000G034082E2AtanRatio = q11EdgeS000G034082E2AtanUp := by
  have hBridge1 : q11EdgeS000G034082E2AtanRatio = N3.frac (-203066064583386442321) (2100231483058545769284) := rfl
  have hInt2 : 0 < (2100231483058545769284 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-106308995468 : Int)-1) * 2100231483058545769284 < (-203066064583386442321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176521965729629866099 rfl
  have hInt4 : (-203066064583386442321 : Int) * 1099511627776 ≤ (-106308995468 : Int) * 2100231483058545769284 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1923709517328915903184 rfl
  have hBridge5 : (rup q11EdgeS000G034082E2AtanRatio) = N3.frac (-106308995468) 1099511627776 := root129_rup_cert (-106308995468 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082E2AtanUp = N3.frac (-26577248867) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-106308995468 : Int) * 274877906944 = (-26577248867 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G034082E2AtanRatio) = q11EdgeS000G034082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G034082E2AtanH0 : Rat := ((991085488185735392213438518218633229482175490611077006502819542881151982113898677105895823769212642844420912000328996199557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G034082E2AtanH1 : Rat := ((817772932533917696790354857250841333423551038140181328991401291520065286370322042839595060442495369 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G034082E2AtanH2 : Rat := ((135145326764816912952475694817971178956062637282491187301168559739114173877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G034082E2AtanH3 : Rat := ((15960519257546551093866267225330034671722258390775 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G034082E2AtanH4 : Rat := ((13196469593102270158998287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G034082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082E2AtanP1 : Rat := ((11301602517627862529961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G034082E2AtanP2 : Rat := ((127726219466452440787268662380203027622661521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G034082E2AtanP3 : Rat := ((1443510963489147809158749733349503796912338588976644586831424330681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G034082E2AtanP4 : Rat := ((16313987139192374427736298682422123966545996214108031363360375246548123548955503734033441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G034082E2AtanP5 : Rat := ((184374198124845109418675528668002971937701760242630539875733554877221349943378517705139639981236415725238425801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G034082E2AtanP6 : Rat := ((2083723901713367819335439674131475532425862111143716153826480266993943798802176890685388579274622314903820776003811103780348837923761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G034082E2AtanH6_exact : hsum (-q11EdgeS000G034082E2AtanDown ^ 2) 6 0 = q11EdgeS000G034082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G034082E2AtanDown = N3.frac (-106308995469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106308995469 : Int) * (-106308995469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11301602517627862529961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E2AtanDown ^ 2) = (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) := pow_two q11EdgeS000G034082E2AtanDown
  have hBridge8 : (q11EdgeS000G034082E2AtanDown ^ 2) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082E2AtanDown ^ 2)) = N3.frac (-11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G034082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G034082E2AtanH5_exact : hsum (-q11EdgeS000G034082E2AtanDown ^ 2) 5 1 = q11EdgeS000G034082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G034082E2AtanDown = N3.frac (-106308995469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106308995469 : Int) * (-106308995469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11301602517627862529961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E2AtanDown ^ 2) = (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) := pow_two q11EdgeS000G034082E2AtanDown
  have hBridge8 : (q11EdgeS000G034082E2AtanDown ^ 2) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082E2AtanDown ^ 2)) = N3.frac (-11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11301602517627862529961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH6)) = q11EdgeS000G034082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082E2AtanDown ^ 2) 5 0 q11EdgeS000G034082E2AtanH6 q11EdgeS000G034082E2AtanH5 q11EdgeS000G034082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9a012208bf9c41b6 : q11EdgeS000G034082E2AtanH4 = N3.frac (13196469593102270158998287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G034082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E2AtanH4_exact : hsum (-q11EdgeS000G034082E2AtanDown ^ 2) 4 2 = q11EdgeS000G034082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G034082E2AtanDown = N3.frac (-106308995469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106308995469 : Int) * (-106308995469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11301602517627862529961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E2AtanDown ^ 2) = (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) := pow_two q11EdgeS000G034082E2AtanDown
  have hBridge8 : (q11EdgeS000G034082E2AtanDown ^ 2) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082E2AtanDown ^ 2)) = N3.frac (-11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082E2AtanH4 = N3.frac (13196469593102270158998287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9a012208bf9c41b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11301602517627862529961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11301602517627862529961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH5) = N3.frac (-11301602517627862529961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11301602517627862529961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13196469593102270158998287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH5)) = N3.frac (13196469593102270158998287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13196469593102270158998287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13196469593102270158998287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH5)) = q11EdgeS000G034082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082E2AtanDown ^ 2) 4 1 q11EdgeS000G034082E2AtanH5 q11EdgeS000G034082E2AtanH4 q11EdgeS000G034082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b2ac727b45455445 : q11EdgeS000G034082E2AtanH3 = N3.frac (15960519257546551093866267225330034671722258390775) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G034082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E2AtanH3_exact : hsum (-q11EdgeS000G034082E2AtanDown ^ 2) 3 3 = q11EdgeS000G034082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G034082E2AtanDown = N3.frac (-106308995469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106308995469 : Int) * (-106308995469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11301602517627862529961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E2AtanDown ^ 2) = (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) := pow_two q11EdgeS000G034082E2AtanDown
  have hBridge8 : (q11EdgeS000G034082E2AtanDown ^ 2) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082E2AtanDown ^ 2)) = N3.frac (-11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082E2AtanH3 = N3.frac (15960519257546551093866267225330034671722258390775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2ac727b45455445
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082E2AtanH4 = N3.frac (13196469593102270158998287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9a012208bf9c41b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11301602517627862529961 : Int) * (13196469593102270158998287 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-16571250441911572339180847792725506356142797423 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH4) = N3.frac (-16571250441911572339180847792725506356142797423) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-16571250441911572339180847792725506356142797423 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15960519257546551093866267225330034671722258390775 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH4)) = N3.frac (15960519257546551093866267225330034671722258390775) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15960519257546551093866267225330034671722258390775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15960519257546551093866267225330034671722258390775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH4)) = q11EdgeS000G034082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082E2AtanDown ^ 2) 3 2 q11EdgeS000G034082E2AtanH4 q11EdgeS000G034082E2AtanH3 q11EdgeS000G034082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_43d172da8cd8185f : q11EdgeS000G034082E2AtanH2 = N3.frac (135145326764816912952475694817971178956062637282491187301168559739114173877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G034082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E2AtanH2_exact : hsum (-q11EdgeS000G034082E2AtanDown ^ 2) 2 4 = q11EdgeS000G034082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G034082E2AtanDown = N3.frac (-106308995469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106308995469 : Int) * (-106308995469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11301602517627862529961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E2AtanDown ^ 2) = (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) := pow_two q11EdgeS000G034082E2AtanDown
  have hBridge8 : (q11EdgeS000G034082E2AtanDown ^ 2) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082E2AtanDown ^ 2)) = N3.frac (-11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082E2AtanH2 = N3.frac (135145326764816912952475694817971178956062637282491187301168559739114173877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_43d172da8cd8185f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082E2AtanH3 = N3.frac (15960519257546551093866267225330034671722258390775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2ac727b45455445
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11301602517627862529961 : Int) * (15960519257546551093866267225330034671722258390775 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-180379444623736085087642547846709352530724555386294494839023552083509775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH3) = N3.frac (-180379444623736085087642547846709352530724555386294494839023552083509775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-180379444623736085087642547846709352530724555386294494839023552083509775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135145326764816912952475694817971178956062637282491187301168559739114173877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH3)) = N3.frac (135145326764816912952475694817971178956062637282491187301168559739114173877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135145326764816912952475694817971178956062637282491187301168559739114173877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135145326764816912952475694817971178956062637282491187301168559739114173877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH3)) = q11EdgeS000G034082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082E2AtanDown ^ 2) 2 3 q11EdgeS000G034082E2AtanH3 q11EdgeS000G034082E2AtanH2 q11EdgeS000G034082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5f79d594ebddfc86 : q11EdgeS000G034082E2AtanH1 = N3.frac (817772932533917696790354857250841333423551038140181328991401291520065286370322042839595060442495369) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G034082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E2AtanH1_exact : hsum (-q11EdgeS000G034082E2AtanDown ^ 2) 1 5 = q11EdgeS000G034082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G034082E2AtanDown = N3.frac (-106308995469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106308995469 : Int) * (-106308995469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11301602517627862529961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E2AtanDown ^ 2) = (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) := pow_two q11EdgeS000G034082E2AtanDown
  have hBridge8 : (q11EdgeS000G034082E2AtanDown ^ 2) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082E2AtanDown ^ 2)) = N3.frac (-11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082E2AtanH1 = N3.frac (817772932533917696790354857250841333423551038140181328991401291520065286370322042839595060442495369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f79d594ebddfc86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082E2AtanH2 = N3.frac (135145326764816912952475694817971178956062637282491187301168559739114173877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_43d172da8cd8185f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11301602517627862529961 : Int) * (135145326764816912952475694817971178956062637282491187301168559739114173877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1527358765210894977242833208145410232830067655709995812736575830496436018408189639748447676028797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH2) = N3.frac (-1527358765210894977242833208145410232830067655709995812736575830496436018408189639748447676028797) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1527358765210894977242833208145410232830067655709995812736575830496436018408189639748447676028797 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817772932533917696790354857250841333423551038140181328991401291520065286370322042839595060442495369 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH2)) = N3.frac (817772932533917696790354857250841333423551038140181328991401291520065286370322042839595060442495369) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817772932533917696790354857250841333423551038140181328991401291520065286370322042839595060442495369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817772932533917696790354857250841333423551038140181328991401291520065286370322042839595060442495369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH2)) = q11EdgeS000G034082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082E2AtanDown ^ 2) 1 4 q11EdgeS000G034082E2AtanH2 q11EdgeS000G034082E2AtanH1 q11EdgeS000G034082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_10e8a61c73f69fbe : q11EdgeS000G034082E2AtanH0 = N3.frac (991085488185735392213438518218633229482175490611077006502819542881151982113898677105895823769212642844420912000328996199557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G034082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E2AtanH0_exact : hsum (-q11EdgeS000G034082E2AtanDown ^ 2) 0 6 = q11EdgeS000G034082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G034082E2AtanDown = N3.frac (-106308995469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106308995469 : Int) * (-106308995469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11301602517627862529961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E2AtanDown ^ 2) = (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) := pow_two q11EdgeS000G034082E2AtanDown
  have hBridge8 : (q11EdgeS000G034082E2AtanDown ^ 2) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082E2AtanDown ^ 2)) = N3.frac (-11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082E2AtanH0 = N3.frac (991085488185735392213438518218633229482175490611077006502819542881151982113898677105895823769212642844420912000328996199557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_10e8a61c73f69fbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082E2AtanH1 = N3.frac (817772932533917696790354857250841333423551038140181328991401291520065286370322042839595060442495369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f79d594ebddfc86
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11301602517627862529961 : Int) * (817772932533917696790354857250841333423551038140181328991401291520065286370322042839595060442495369 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3080714877724414804090363002526342134761239628174045936984309386997352362585182826517637243640422258401809209178788750203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH1) = N3.frac (-3080714877724414804090363002526342134761239628174045936984309386997352362585182826517637243640422258401809209178788750203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3080714877724414804090363002526342134761239628174045936984309386997352362585182826517637243640422258401809209178788750203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991085488185735392213438518218633229482175490611077006502819542881151982113898677105895823769212642844420912000328996199557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH1)) = N3.frac (991085488185735392213438518218633229482175490611077006502819542881151982113898677105895823769212642844420912000328996199557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991085488185735392213438518218633229482175490611077006502819542881151982113898677105895823769212642844420912000328996199557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991085488185735392213438518218633229482175490611077006502819542881151982113898677105895823769212642844420912000328996199557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082E2AtanDown ^ 2)) * q11EdgeS000G034082E2AtanH1)) = q11EdgeS000G034082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082E2AtanDown ^ 2) 0 5 q11EdgeS000G034082E2AtanH1 q11EdgeS000G034082E2AtanH0 q11EdgeS000G034082E2AtanH1_exact hBridge33
theorem q11EdgeS000G034082E2AtanP0_exact : (q11EdgeS000G034082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G034082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G034082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_997b188c74407221 : q11EdgeS000G034082E2AtanP1 = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G034082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E2AtanP1_exact : (q11EdgeS000G034082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G034082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G034082E2AtanP1 = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_997b188c74407221
  have hBridge2 : q11EdgeS000G034082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082E2AtanDown = N3.frac (-106308995469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106308995469 : Int) * (-106308995469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11301602517627862529961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E2AtanDown ^ 2) = (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) := pow_two q11EdgeS000G034082E2AtanDown
  have hBridge10 : (q11EdgeS000G034082E2AtanDown ^ 2) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11301602517627862529961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11301602517627862529961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082E2AtanP0 * (q11EdgeS000G034082E2AtanDown ^ 2)) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11301602517627862529961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11301602517627862529961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082E2AtanP0 * (q11EdgeS000G034082E2AtanDown ^ 2)) = q11EdgeS000G034082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E2AtanDown ^ 2) 0 q11EdgeS000G034082E2AtanP0 q11EdgeS000G034082E2AtanP1 q11EdgeS000G034082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_62cfa4fb455833a1 : q11EdgeS000G034082E2AtanP2 = N3.frac (127726219466452440787268662380203027622661521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G034082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E2AtanP2_exact : (q11EdgeS000G034082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G034082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G034082E2AtanP2 = N3.frac (127726219466452440787268662380203027622661521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_62cfa4fb455833a1
  have hBridge2 : q11EdgeS000G034082E2AtanP1 = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_997b188c74407221
  have hBridge3 : q11EdgeS000G034082E2AtanDown = N3.frac (-106308995469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106308995469 : Int) * (-106308995469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11301602517627862529961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E2AtanDown ^ 2) = (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) := pow_two q11EdgeS000G034082E2AtanDown
  have hBridge10 : (q11EdgeS000G034082E2AtanDown ^ 2) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11301602517627862529961 : Int) * (11301602517627862529961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (127726219466452440787268662380203027622661521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082E2AtanP1 * (q11EdgeS000G034082E2AtanDown ^ 2)) = N3.frac (127726219466452440787268662380203027622661521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127726219466452440787268662380203027622661521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (127726219466452440787268662380203027622661521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082E2AtanP1 * (q11EdgeS000G034082E2AtanDown ^ 2)) = q11EdgeS000G034082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E2AtanDown ^ 2) 1 q11EdgeS000G034082E2AtanP1 q11EdgeS000G034082E2AtanP2 q11EdgeS000G034082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c25aa999c3bb30bf : q11EdgeS000G034082E2AtanP3 = N3.frac (1443510963489147809158749733349503796912338588976644586831424330681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G034082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E2AtanP3_exact : (q11EdgeS000G034082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G034082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G034082E2AtanP3 = N3.frac (1443510963489147809158749733349503796912338588976644586831424330681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c25aa999c3bb30bf
  have hBridge2 : q11EdgeS000G034082E2AtanP2 = N3.frac (127726219466452440787268662380203027622661521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_62cfa4fb455833a1
  have hBridge3 : q11EdgeS000G034082E2AtanDown = N3.frac (-106308995469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106308995469 : Int) * (-106308995469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11301602517627862529961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E2AtanDown ^ 2) = (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) := pow_two q11EdgeS000G034082E2AtanDown
  have hBridge10 : (q11EdgeS000G034082E2AtanDown ^ 2) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127726219466452440787268662380203027622661521 : Int) * (11301602517627862529961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1443510963489147809158749733349503796912338588976644586831424330681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082E2AtanP2 * (q11EdgeS000G034082E2AtanDown ^ 2)) = N3.frac (1443510963489147809158749733349503796912338588976644586831424330681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1443510963489147809158749733349503796912338588976644586831424330681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1443510963489147809158749733349503796912338588976644586831424330681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082E2AtanP2 * (q11EdgeS000G034082E2AtanDown ^ 2)) = q11EdgeS000G034082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E2AtanDown ^ 2) 2 q11EdgeS000G034082E2AtanP2 q11EdgeS000G034082E2AtanP3 q11EdgeS000G034082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4e434d3c6a0f41e9 : q11EdgeS000G034082E2AtanP4 = N3.frac (16313987139192374427736298682422123966545996214108031363360375246548123548955503734033441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G034082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E2AtanP4_exact : (q11EdgeS000G034082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G034082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G034082E2AtanP4 = N3.frac (16313987139192374427736298682422123966545996214108031363360375246548123548955503734033441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e434d3c6a0f41e9
  have hBridge2 : q11EdgeS000G034082E2AtanP3 = N3.frac (1443510963489147809158749733349503796912338588976644586831424330681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c25aa999c3bb30bf
  have hBridge3 : q11EdgeS000G034082E2AtanDown = N3.frac (-106308995469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106308995469 : Int) * (-106308995469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11301602517627862529961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E2AtanDown ^ 2) = (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) := pow_two q11EdgeS000G034082E2AtanDown
  have hBridge10 : (q11EdgeS000G034082E2AtanDown ^ 2) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1443510963489147809158749733349503796912338588976644586831424330681 : Int) * (11301602517627862529961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16313987139192374427736298682422123966545996214108031363360375246548123548955503734033441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082E2AtanP3 * (q11EdgeS000G034082E2AtanDown ^ 2)) = N3.frac (16313987139192374427736298682422123966545996214108031363360375246548123548955503734033441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16313987139192374427736298682422123966545996214108031363360375246548123548955503734033441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16313987139192374427736298682422123966545996214108031363360375246548123548955503734033441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082E2AtanP3 * (q11EdgeS000G034082E2AtanDown ^ 2)) = q11EdgeS000G034082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E2AtanDown ^ 2) 3 q11EdgeS000G034082E2AtanP3 q11EdgeS000G034082E2AtanP4 q11EdgeS000G034082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0002eccebfafa044 : q11EdgeS000G034082E2AtanP5 = N3.frac (184374198124845109418675528668002971937701760242630539875733554877221349943378517705139639981236415725238425801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G034082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E2AtanP5_exact : (q11EdgeS000G034082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G034082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G034082E2AtanP5 = N3.frac (184374198124845109418675528668002971937701760242630539875733554877221349943378517705139639981236415725238425801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0002eccebfafa044
  have hBridge2 : q11EdgeS000G034082E2AtanP4 = N3.frac (16313987139192374427736298682422123966545996214108031363360375246548123548955503734033441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e434d3c6a0f41e9
  have hBridge3 : q11EdgeS000G034082E2AtanDown = N3.frac (-106308995469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106308995469 : Int) * (-106308995469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11301602517627862529961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E2AtanDown ^ 2) = (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) := pow_two q11EdgeS000G034082E2AtanDown
  have hBridge10 : (q11EdgeS000G034082E2AtanDown ^ 2) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16313987139192374427736298682422123966545996214108031363360375246548123548955503734033441 : Int) * (11301602517627862529961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (184374198124845109418675528668002971937701760242630539875733554877221349943378517705139639981236415725238425801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082E2AtanP4 * (q11EdgeS000G034082E2AtanDown ^ 2)) = N3.frac (184374198124845109418675528668002971937701760242630539875733554877221349943378517705139639981236415725238425801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184374198124845109418675528668002971937701760242630539875733554877221349943378517705139639981236415725238425801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (184374198124845109418675528668002971937701760242630539875733554877221349943378517705139639981236415725238425801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082E2AtanP4 * (q11EdgeS000G034082E2AtanDown ^ 2)) = q11EdgeS000G034082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E2AtanDown ^ 2) 4 q11EdgeS000G034082E2AtanP4 q11EdgeS000G034082E2AtanP5 q11EdgeS000G034082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eb0fe0381f162bc0 : q11EdgeS000G034082E2AtanP6 = N3.frac (2083723901713367819335439674131475532425862111143716153826480266993943798802176890685388579274622314903820776003811103780348837923761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G034082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E2AtanP6_exact : (q11EdgeS000G034082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G034082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G034082E2AtanP6 = N3.frac (2083723901713367819335439674131475532425862111143716153826480266993943798802176890685388579274622314903820776003811103780348837923761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eb0fe0381f162bc0
  have hBridge2 : q11EdgeS000G034082E2AtanP5 = N3.frac (184374198124845109418675528668002971937701760242630539875733554877221349943378517705139639981236415725238425801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0002eccebfafa044
  have hBridge3 : q11EdgeS000G034082E2AtanDown = N3.frac (-106308995469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106308995469 : Int) * (-106308995469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11301602517627862529961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E2AtanDown ^ 2) = (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanDown) := pow_two q11EdgeS000G034082E2AtanDown
  have hBridge10 : (q11EdgeS000G034082E2AtanDown ^ 2) = N3.frac (11301602517627862529961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (184374198124845109418675528668002971937701760242630539875733554877221349943378517705139639981236415725238425801 : Int) * (11301602517627862529961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2083723901713367819335439674131475532425862111143716153826480266993943798802176890685388579274622314903820776003811103780348837923761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082E2AtanP5 * (q11EdgeS000G034082E2AtanDown ^ 2)) = N3.frac (2083723901713367819335439674131475532425862111143716153826480266993943798802176890685388579274622314903820776003811103780348837923761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2083723901713367819335439674131475532425862111143716153826480266993943798802176890685388579274622314903820776003811103780348837923761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2083723901713367819335439674131475532425862111143716153826480266993943798802176890685388579274622314903820776003811103780348837923761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082E2AtanP5 * (q11EdgeS000G034082E2AtanDown ^ 2)) = q11EdgeS000G034082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E2AtanDown ^ 2) 5 q11EdgeS000G034082E2AtanP5 q11EdgeS000G034082E2AtanP6 q11EdgeS000G034082E2AtanP5_exact hBridge19
def q11EdgeS000G034082E2AtanSeries : QI := ⟨((-1655861989464049477517854494013016176283217569484148142561367001013494586929852071051279652002339218547735640970519740827975237501403217182494626567646122403069 : Rat) / (5005 * 2 ^ 520)), ((-1655861989448254556705507014960902586664583330404833460947259783410290686070685706145687603095198695200163333823208823675696424895521441979315589776580482112259 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G034082E2AtanShifted : QI := ⟨((243441077848200166936014969240595132201821282989588374793698971573905258870688148806431290427937523849785141417541516086657696749050405265995445823528320374298718152619896211 : Rat) / (477313995361328125 * 2 ^ 520)), ((243441077849706487970132266541035662143582171335184407381374136872407336396130811476453844114083858678013683568880236141278456774494067613565372308685735963926168429147017837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS000G034082E2AtanPositive : QI := ⟨((2330044808645904282026864247666230833070799252435029654606157232757883458513280483257835705630348069264950408208658996570969233832142831876112824577827035607572155985535872403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2330044808647410603069173204962931458042268147996936754072254544776608305674405082576518834141997102166774333766043291778860087784615713301383317247490529393315560902355407469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS000G034082E2AtanValue : QI := ⟨((390932875863 : Rat) / 274877906944), ((781865751727 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_72825d9d90cdd7cd : q11EdgeS000G034082E2AtanSeries.lo = N3.frac (-1655861989464049477517854494013016176283217569484148142561367001013494586929852071051279652002339218547735640970519740827975237501403217182494626567646122403069) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c2c5675237a21d5 : q11EdgeS000G034082E2AtanSeries.hi = N3.frac (-1655861989448254556705507014960902586664583330404833460947259783410290686070685706145687603095198695200163333823208823675696424895521441979315589776580482112259) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E2AtanSeries_exact : atser q11EdgeS000G034082E2AtanRatio = q11EdgeS000G034082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G034082E2AtanRatio q11EdgeS000G034082E2AtanDown q11EdgeS000G034082E2AtanUp q11EdgeS000G034082E2AtanH0 q11EdgeS000G034082E2AtanP6 q11EdgeS000G034082E2AtanSeries
    q11EdgeS000G034082E2AtanDown_exact q11EdgeS000G034082E2AtanUp_exact q11EdgeS000G034082E2AtanH0_exact q11EdgeS000G034082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082E2AtanDown = N3.frac (-106308995469) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G034082E2AtanUp = N3.frac (-26577248867) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G034082E2AtanH0 = N3.frac (991085488185735392213438518218633229482175490611077006502819542881151982113898677105895823769212642844420912000328996199557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_10e8a61c73f69fbe
  have hBridge7 : q11EdgeS000G034082E2AtanP6 = N3.frac (2083723901713367819335439674131475532425862111143716153826480266993943798802176890685388579274622314903820776003811103780348837923761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eb0fe0381f162bc0
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-106308995469 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106308995468 rfl
  have hBridge11 : q11EdgeS000G034082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-106308995469 : Int) * (991085488185735392213438518218633229482175490611077006502819542881151982113898677105895823769212642844420912000328996199557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-105361302672928996841251373314214753944393431447635837525518326319877037272046823506375773162267249349845058005771822983488023332807233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanH0) = N3.frac (-105361302672928996841251373314214753944393431447635837525518326319877037272046823506375773162267249349845058005771822983488023332807233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS000G034082E2AtanDown) = N3.frac (106308995469) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-106308995469) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (106308995469 : Int) * (2083723901713367819335439674131475532425862111143716153826480266993943798802176890685388579274622314903820776003811103780348837923761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (221518594825893420842461666908365868886945337751996095004961397716077081557301270699209482778610170981796574046977218558516993382076523516438909 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS000G034082E2AtanDown) * q11EdgeS000G034082E2AtanP6) = N3.frac (221518594825893420842461666908365868886945337751996095004961397716077081557301270699209482778610170981796574046977218558516993382076523516438909) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (221518594825893420842461666908365868886945337751996095004961397716077081557301270699209482778610170981796574046977218558516993382076523516438909 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (221518594825893420842461666908365868886945337751996095004961397716077081557301270699209482778610170981796574046977218558516993382076523516438909 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS000G034082E2AtanDown) * q11EdgeS000G034082E2AtanP6) / (13 : Rat)) = N3.frac (221518594825893420842461666908365868886945337751996095004961397716077081557301270699209482778610170981796574046977218558516993382076523516438909) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-105361302672928996841251373314214753944393431447635837525518326319877037272046823506375773162267249349845058005771822983488023332807233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (221518594825893420842461666908365868886945337751996095004961397716077081557301270699209482778610170981796574046977218558516993382076523516438909 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1655861989464049477517854494013016176283217569484148142561367001013494586929852071051279652002339218547735640970519740827975237501403217182494626567646122403069 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanH0) - (((-q11EdgeS000G034082E2AtanDown) * q11EdgeS000G034082E2AtanP6) / (13 : Rat))) = N3.frac (-1655861989464049477517854494013016176283217569484148142561367001013494586929852071051279652002339218547735640970519740827975237501403217182494626567646122403069) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-105361302672928996841251373314214753944393431447635837525518326319877037272046823506375773162267249349845058005771822983488023332807233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (221518594825893420842461666908365868886945337751996095004961397716077081557301270699209482778610170981796574046977218558516993382076523516438909 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1655861989463878908199838556078967480799698127765105194651297964020340766653610691698480530023900827245996111138863757465959065043113159097590427644538464443139 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanH0) + (((-q11EdgeS000G034082E2AtanDown) * q11EdgeS000G034082E2AtanP6) / (13 : Rat))) = N3.frac (-1655861989463878908199838556078967480799698127765105194651297964020340766653610691698480530023900827245996111138863757465959065043113159097590427644538464443139) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-26577248867 : Int) * 1099511627776 - (-106308995469 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS000G034082E2AtanUp - q11EdgeS000G034082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1655861989463878908199838556078967480799698127765105194651297964020340766653610691698480530023900827245996111138863757465959065043113159097590427644538464443139 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1655861989448254556705507014960902586664583330404833460947259783410290686070685706145687603095198695200163333823208823675696424895521441979315589776580482112259 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanH0) + (((-q11EdgeS000G034082E2AtanDown) * q11EdgeS000G034082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G034082E2AtanUp - q11EdgeS000G034082E2AtanDown)) = N3.frac (-1655861989448254556705507014960902586664583330404833460947259783410290686070685706145687603095198695200163333823208823675696424895521441979315589776580482112259) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS000G034082E2AtanSeries.lo = N3.frac (-1655861989464049477517854494013016176283217569484148142561367001013494586929852071051279652002339218547735640970519740827975237501403217182494626567646122403069) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72825d9d90cdd7cd
  have hBridge53 : q11EdgeS000G034082E2AtanSeries.hi = N3.frac (-1655861989448254556705507014960902586664583330404833460947259783410290686070685706145687603095198695200163333823208823675696424895521441979315589776580482112259) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c2c5675237a21d5
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1655861989464049477517854494013016176283217569484148142561367001013494586929852071051279652002339218547735640970519740827975237501403217182494626567646122403069 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1655861989464049477517854494013016176283217569484148142561367001013494586929852071051279652002339218547735640970519740827975237501403217182494626567646122403069 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanH0) - (((-q11EdgeS000G034082E2AtanDown) * q11EdgeS000G034082E2AtanP6) / (13 : Rat))) = q11EdgeS000G034082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1655861989448254556705507014960902586664583330404833460947259783410290686070685706145687603095198695200163333823208823675696424895521441979315589776580482112259 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1655861989448254556705507014960902586664583330404833460947259783410290686070685706145687603095198695200163333823208823675696424895521441979315589776580482112259 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS000G034082E2AtanDown * q11EdgeS000G034082E2AtanH0) + (((-q11EdgeS000G034082E2AtanDown) * q11EdgeS000G034082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G034082E2AtanUp - q11EdgeS000G034082E2AtanDown)) = q11EdgeS000G034082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_abf22f2b421e6a2f : q11EdgeS000G034082E2AtanShifted.lo = N3.frac (243441077848200166936014969240595132201821282989588374793698971573905258870688148806431290427937523849785141417541516086657696749050405265995445823528320374298718152619896211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28d5a51b7955a213 : q11EdgeS000G034082E2AtanShifted.hi = N3.frac (243441077849706487970132266541035662143582171335184407381374136872407336396130811476453844114083858678013683568880236141278456774494067613565372308685735963926168429147017837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E2AtanShifted_exact : atanS q11EdgeS000G034082E2AtanReduced = q11EdgeS000G034082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G034082E2AtanReduced q11EdgeS000G034082E2AtanRatio q11EdgeS000G034082E2AtanIndex q11EdgeS000G034082E2AtanSeries q11EdgeS000G034082E2AtanShifted
    q11EdgeS000G034082E2AtanIndex_exact q11EdgeS000G034082E2AtanRatio_exact q11EdgeS000G034082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS000G034082E2AtanSeries.lo = N3.frac (-1655861989464049477517854494013016176283217569484148142561367001013494586929852071051279652002339218547735640970519740827975237501403217182494626567646122403069) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72825d9d90cdd7cd
  have hBridge9 : q11EdgeS000G034082E2AtanSeries.hi = N3.frac (-1655861989448254556705507014960902586664583330404833460947259783410290686070685706145687603095198695200163333823208823675696424895521441979315589776580482112259) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c2c5675237a21d5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1655861989464049477517854494013016176283217569484148142561367001013494586929852071051279652002339218547735640970519740827975237501403217182494626567646122403069 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (243441077848200166936014969240595132201821282989588374793698971573905258870688148806431290427937523849785141417541516086657696749050405265995445823528320374298718152619896211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS000G034082E2AtanSeries.lo) = N3.frac (243441077848200166936014969240595132201821282989588374793698971573905258870688148806431290427937523849785141417541516086657696749050405265995445823528320374298718152619896211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1655861989448254556705507014960902586664583330404833460947259783410290686070685706145687603095198695200163333823208823675696424895521441979315589776580482112259 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (243441077849706487970132266541035662143582171335184407381374136872407336396130811476453844114083858678013683568880236141278456774494067613565372308685735963926168429147017837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS000G034082E2AtanSeries.hi) = N3.frac (243441077849706487970132266541035662143582171335184407381374136872407336396130811476453844114083858678013683568880236141278456774494067613565372308685735963926168429147017837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS000G034082E2AtanShifted.lo = N3.frac (243441077848200166936014969240595132201821282989588374793698971573905258870688148806431290427937523849785141417541516086657696749050405265995445823528320374298718152619896211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abf22f2b421e6a2f
  have hBridge21 : q11EdgeS000G034082E2AtanShifted.hi = N3.frac (243441077849706487970132266541035662143582171335184407381374136872407336396130811476453844114083858678013683568880236141278456774494067613565372308685735963926168429147017837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28d5a51b7955a213
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (243441077848200166936014969240595132201821282989588374793698971573905258870688148806431290427937523849785141417541516086657696749050405265995445823528320374298718152619896211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (243441077848200166936014969240595132201821282989588374793698971573905258870688148806431290427937523849785141417541516086657696749050405265995445823528320374298718152619896211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS000G034082E2AtanSeries.lo) = q11EdgeS000G034082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (243441077849706487970132266541035662143582171335184407381374136872407336396130811476453844114083858678013683568880236141278456774494067613565372308685735963926168429147017837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (243441077849706487970132266541035662143582171335184407381374136872407336396130811476453844114083858678013683568880236141278456774494067613565372308685735963926168429147017837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS000G034082E2AtanSeries.hi) = q11EdgeS000G034082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS000G034082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7405669ebf261b06 : q11EdgeS000G034082E2AtanPositive.lo = N3.frac (2330044808645904282026864247666230833070799252435029654606157232757883458513280483257835705630348069264950408208658996570969233832142831876112824577827035607572155985535872403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e174eae7ed41d9e : q11EdgeS000G034082E2AtanPositive.hi = N3.frac (2330044808647410603069173204962931458042268147996936754072254544776608305674405082576518834141997102166774333766043291778860087784615713301383317247490529393315560902355407469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E2AtanPositive_exact : atanP q11EdgeS000G034082E2AtanMagnitude = q11EdgeS000G034082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G034082E2AtanMagnitude q11EdgeS000G034082E2AtanReduced q11EdgeS000G034082E2AtanShifted q11EdgeS000G034082E2AtanPositive
    q11EdgeS000G034082E2AtanReduced_exact q11EdgeS000G034082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082E2AtanMagnitude = N3.frac (506117176283386442321) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (1 : Int) * 75762777925000000000 < (506117176283386442321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430354398358386442320 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G034082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G034082E2AtanShifted.lo = N3.frac (243441077848200166936014969240595132201821282989588374793698971573905258870688148806431290427937523849785141417541516086657696749050405265995445823528320374298718152619896211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abf22f2b421e6a2f
  have hBridge24 : q11EdgeS000G034082E2AtanShifted.hi = N3.frac (243441077849706487970132266541035662143582171335184407381374136872407336396130811476453844114083858678013683568880236141278456774494067613565372308685735963926168429147017837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28d5a51b7955a213
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (243441077849706487970132266541035662143582171335184407381374136872407336396130811476453844114083858678013683568880236141278456774494067613565372308685735963926168429147017837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2330044808645904282026864247666230833070799252435029654606157232757883458513280483257835705630348069264950408208658996570969233832142831876112824577827035607572155985535872403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082E2AtanShifted.hi) = N3.frac (2330044808645904282026864247666230833070799252435029654606157232757883458513280483257835705630348069264950408208658996570969233832142831876112824577827035607572155985535872403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (243441077848200166936014969240595132201821282989588374793698971573905258870688148806431290427937523849785141417541516086657696749050405265995445823528320374298718152619896211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2330044808647410603069173204962931458042268147996936754072254544776608305674405082576518834141997102166774333766043291778860087784615713301383317247490529393315560902355407469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082E2AtanShifted.lo) = N3.frac (2330044808647410603069173204962931458042268147996936754072254544776608305674405082576518834141997102166774333766043291778860087784615713301383317247490529393315560902355407469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G034082E2AtanPositive.lo = N3.frac (2330044808645904282026864247666230833070799252435029654606157232757883458513280483257835705630348069264950408208658996570969233832142831876112824577827035607572155985535872403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7405669ebf261b06
  have hBridge46 : q11EdgeS000G034082E2AtanPositive.hi = N3.frac (2330044808647410603069173204962931458042268147996936754072254544776608305674405082576518834141997102166774333766043291778860087784615713301383317247490529393315560902355407469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e174eae7ed41d9e
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2330044808645904282026864247666230833070799252435029654606157232757883458513280483257835705630348069264950408208658996570969233832142831876112824577827035607572155985535872403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2330044808645904282026864247666230833070799252435029654606157232757883458513280483257835705630348069264950408208658996570969233832142831876112824577827035607572155985535872403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082E2AtanShifted.hi) = q11EdgeS000G034082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2330044808647410603069173204962931458042268147996936754072254544776608305674405082576518834141997102166774333766043291778860087784615713301383317247490529393315560902355407469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2330044808647410603069173204962931458042268147996936754072254544776608305674405082576518834141997102166774333766043291778860087784615713301383317247490529393315560902355407469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082E2AtanShifted.lo) = q11EdgeS000G034082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G034082E2AtanValue_exact : atanI q11EdgeS000G034082E2AtanArgument = q11EdgeS000G034082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G034082E2AtanArgument q11EdgeS000G034082E2AtanMagnitude q11EdgeS000G034082E2AtanPositive q11EdgeS000G034082E2AtanValue
    q11EdgeS000G034082E2AtanMagnitude_exact q11EdgeS000G034082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082E2AtanArgument = N3.frac (506117176283386442321) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (0 : Int) * 75762777925000000000 ≤ (506117176283386442321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506117176283386442321 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G034082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082E2AtanPositive.lo = N3.frac (2330044808645904282026864247666230833070799252435029654606157232757883458513280483257835705630348069264950408208658996570969233832142831876112824577827035607572155985535872403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7405669ebf261b06
  have hBridge10 : q11EdgeS000G034082E2AtanPositive.hi = N3.frac (2330044808647410603069173204962931458042268147996936754072254544776608305674405082576518834141997102166774333766043291778860087784615713301383317247490529393315560902355407469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e174eae7ed41d9e
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1563731503452 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2330044808645904282026864247666230833070799252435029654606157232757883458513280483257835705630348069264950408208658996570969233832142831876112824577827035607572155985535872403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1396035919307143727481074995998221028706912265173175004012356382066266999328244871993609691944557004887219916615751242930758297299540405257438829708135403030328577462766665728 rfl
  have hInt13 : (2330044808645904282026864247666230833070799252435029654606157232757883458513280483257835705630348069264950408208658996570969233832142831876112824577827035607572155985535872403 : Int) * 1099511627776 < ((1563731503452 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 242296079944875278460526447263992346977517078871378923124030947665847965772294742725466989264558025766798868790092572609354939601675233965752098350347284969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS000G034082E2AtanPositive.lo) = N3.frac (1563731503452) 1099511627776 := root129_rdn_cert (1563731503452 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1563731503454 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2330044808647410603069173204962931458042268147996936754072254544776608305674405082576518834141997102166774333766043291778860087784615713301383317247490529393315560902355407469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1413921421237487324340050309272286570047900033988017140602294346319072777868772455865957354636047163175055652016496576416786256794519062357431808175644437379257458715938258943 rfl
  have hInt17 : (2330044808647410603069173204962931458042268147996936754072254544776608305674405082576518834141997102166774333766043291778860087784615713301383317247490529393315560902355407469 : Int) * 1099511627776 ≤ (1563731503454 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 224410578014531681601551133989926805636529310056536786534092983413042187231767158853119326573067867478963133389347239123326980106696576865759119882838250620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS000G034082E2AtanPositive.hi) = N3.frac (1563731503454) 1099511627776 := root129_rup_cert (1563731503454 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G034082E2AtanValue.lo = N3.frac (390932875863) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G034082E2AtanValue.hi = N3.frac (781865751727) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1563731503452 : Int) * 274877906944 = (390932875863 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G034082E2AtanPositive.lo) = q11EdgeS000G034082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1563731503454 : Int) * 549755813888 = (781865751727 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G034082E2AtanPositive.hi) = q11EdgeS000G034082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G034082E2 : EV := ⟨⟨((-747768048183 : Rat) / 1099511627776), ((-373884023759 : Rat) / 549755813888)⟩, ⟨((-1965377937337 : Rat) / 2199023255552), ((-1965377934053 : Rat) / 2199023255552)⟩, ⟨((390932875863 : Rat) / 274877906944), ((781865751727 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G034082E2AtU_exact : edge q11EdgeS000G034082E2U q11EdgeS000G034082Y = q11EdgeS000G034082E2 := by
  refine q11Edge082_exact q11EdgeS000G034082E2U q11EdgeS000G034082Y q11EdgeS000G034082E2LogArgument q11EdgeS000G034082E2AtanArgument q11EdgeS000G034082E2LogValue q11EdgeS000G034082E2AtanValue q11EdgeS000G034082E2
    q11EdgeS000G034082E2LogArgument_exact q11EdgeS000G034082E2AtanArgument_exact q11EdgeS000G034082E2LogValue_exact q11EdgeS000G034082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082E2U = N3.frac (506117176283386442321) (1250875650505354645000) := rfl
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
  have hInt18 : (0 : Int) * 1250875650505354645000 ≤ (506117176283386442321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506117176283386442321 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G034082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250175130101070929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250175130101070928 rfl
  have hInt22 : (0 : Int) * 250175130101070929 ≤ (15152555585000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15152555585000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G034082E2LogValue.lo = N3.frac (-1965377937337) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G034082E2LogValue.hi = N3.frac (-1965377934053) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1965377937337 : Int) * (2199023255552 : Int) = (-1965377937337 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E2LogValue.lo) = N3.frac (-1965377937337) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1965377934053 : Int) * (2199023255552 : Int) = (-1965377934053 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E2LogValue.hi) = N3.frac (-1965377934053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G034082E2AtanValue.lo = N3.frac (390932875863) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G034082E2AtanValue.hi = N3.frac (781865751727) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1965377937337 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4164401192889 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4164401192889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (506117176283386442321 : Int) * (-4164401192889 : Int) * (2750704645265010725456225239040000 : Int) = (-2107674972656146799914142193855369 : Int) * 1250875650505354645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E2LogValue.lo) - (1 : Rat))) = N3.frac (-2107674972656146799914142193855369) (2750704645265010725456225239040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074494002056644814631337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15152555585000000 : Int) * (390932875863 : Int) * (1074494002056644814631337984 : Int) = (92556752054968942888359375 : Int) * 250175130101070929 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G034082Y * q11EdgeS000G034082E2AtanValue.lo) = N3.frac (92556752054968942888359375) (1074494002056644814631337984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074494002056644814631337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2750704645265010725456225239040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2107674972656146799914142193855369 : Int) * 1074494002056644814631337984 + (92556752054968942888359375 : Int) * 2750704645265010725456225239040000) * (2750704645265010725456225239040000 : Int) = (-1870729687395426306119942193855369 : Int) * 2750704645265010725456225239040000 * 1074494002056644814631337984 := rfl
  have hBridge57 : ((q11EdgeS000G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082E2AtanValue.lo)) = N3.frac (-1870729687395426306119942193855369) (2750704645265010725456225239040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1965377934053 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4164401189605 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4164401189605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550140929053002145091245047808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (506117176283386442321 : Int) * (-4164401189605 : Int) * (550140929053002145091245047808000 : Int) = (-421534994198811598599900223454641 : Int) * 1250875650505354645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E2LogValue.hi) - (1 : Rat))) = N3.frac (-421534994198811598599900223454641) (550140929053002145091245047808000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15152555585000000 : Int) * (781865751727 : Int) * (2148988004113289629262675968 : Int) = (185113504110174644457734375 : Int) * 250175130101070929 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G034082Y * q11EdgeS000G034082E2AtanValue.hi) = N3.frac (185113504110174644457734375) (2148988004113289629262675968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550140929053002145091245047808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550140929053002145091245047808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-421534994198811598599900223454641 : Int) * 2148988004113289629262675968 + (185113504110174644457734375 : Int) * 550140929053002145091245047808000) * (550140929053002145091245047808000 : Int) = (-374145937146606889618720223454641 : Int) * 550140929053002145091245047808000 * 2148988004113289629262675968 := rfl
  have hBridge77 : ((q11EdgeS000G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082E2AtanValue.hi)) = N3.frac (-374145937146606889618720223454641) (550140929053002145091245047808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2750704645265010725456225239040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-747768048183 : Int) * 2750704645265010725456225239040000 ≤ (-1870729687395426306119942193855369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 695655337573906942822098357190656 rfl
  have hInt80 : (-1870729687395426306119942193855369 : Int) * 1099511627776 < ((-747768048183 : Int)+1) * 2750704645265010725456225239040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2055049307691103782634126881849343 rfl
  have hBridge81 : (rdn ((q11EdgeS000G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082E2AtanValue.lo))) = N3.frac (-747768048183) 1099511627776 := root129_rdn_cert (-747768048183 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550140929053002145091245047808000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-747768047518 : Int)-1) * 550140929053002145091245047808000 < (-374145937146606889618720223454641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409389740343630607623190776643583 rfl
  have hInt84 : (-374145937146606889618720223454641 : Int) * 1099511627776 ≤ (-747768047518 : Int) * 550140929053002145091245047808000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140751188709371537468054271164416 rfl
  have hBridge85 : (rup ((q11EdgeS000G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082E2AtanValue.hi))) = N3.frac (-747768047518) 1099511627776 := root129_rup_cert (-747768047518 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G034082E2.g.lo = N3.frac (-747768048183) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-747768048183 : Int) * 1099511627776 = (-747768048183 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082E2AtanValue.lo))) = q11EdgeS000G034082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G034082E2.g.hi = N3.frac (-373884023759) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-747768047518 : Int) * 549755813888 = (-373884023759 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082E2AtanValue.hi))) = q11EdgeS000G034082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G034082E2.l.lo = N3.frac (-1965377937337) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1965377937337 : Int) * 2199023255552 = (-1965377937337 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E2LogValue.lo) = q11EdgeS000G034082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G034082E2.l.hi = N3.frac (-1965377934053) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1965377934053 : Int) * 2199023255552 = (-1965377934053 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E2LogValue.hi) = q11EdgeS000G034082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G034082E2.a.lo = N3.frac (390932875863) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (390932875863 : Int) * 274877906944 = (390932875863 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G034082E2AtanValue.lo = q11EdgeS000G034082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G034082E2.a.hi = N3.frac (781865751727) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (781865751727 : Int) * 549755813888 = (781865751727 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G034082E2AtanValue.hi = q11EdgeS000G034082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G034082E2_exact : edge (q11EdgeS000G034082X - 2) q11EdgeS000G034082Y = q11EdgeS000G034082E2 := by
  rw [q11EdgeS000G034082E2U_exact]
  exact q11EdgeS000G034082E2AtU_exact

end Li2Lean.P0.Q11Data
end
