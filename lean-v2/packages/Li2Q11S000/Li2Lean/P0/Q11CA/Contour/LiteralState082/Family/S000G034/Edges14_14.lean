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
def q11EdgeS000G034082E0U : Rat := ((3007868477294095732321 : Rat) / 1250875650505354645000)
def q11EdgeS000G034082E0LogArgument : Rat := ((9053012775218414961329249190003425284047041 : Rat) / 1564689893027194140345171817223076025000000)
def q11EdgeS000G034082E0AtanArgument : Rat := ((3007868477294095732321 : Rat) / 75762777925000000000)
theorem q11EdgeS000G034082E0U_exact : q11EdgeS000G034082X = q11EdgeS000G034082E0U := by
  have hBridge1 : q11EdgeS000G034082X = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hBridge2 : q11EdgeS000G034082E0U = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007868477294095732321 : Int) * 1250875650505354645000 = (3007868477294095732321 : Int) * 1250875650505354645000 := rfl
  have hBridge6 : q11EdgeS000G034082X = q11EdgeS000G034082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G034082E0LogArgument_exact : q11EdgeS000G034082E0U ^ 2 + q11EdgeS000G034082Y ^ 2 = q11EdgeS000G034082E0LogArgument := by
  have hBridge1 : q11EdgeS000G034082E0U = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hInt2 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007868477294095732321 : Int) * (3007868477294095732321 : Int) * (1564689893027194140345171817223076025000000 : Int) = (9047272776699502094023624190003425284047041 : Int) * 1250875650505354645000 * 1250875650505354645000 := rfl
  have hBridge6 : (q11EdgeS000G034082E0U * q11EdgeS000G034082E0U) = N3.frac (9047272776699502094023624190003425284047041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E0U ^ 2) = (q11EdgeS000G034082E0U * q11EdgeS000G034082E0U) := pow_two q11EdgeS000G034082E0U
  have hBridge8 : (q11EdgeS000G034082E0U ^ 2) = N3.frac (9047272776699502094023624190003425284047041) (1564689893027194140345171817223076025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9047272776699502094023624190003425284047041 : Int) * 62587595721087765613806872688923041 + (229599940756514692225000000000000 : Int) * 1564689893027194140345171817223076025000000) * (1564689893027194140345171817223076025000000 : Int) = (9053012775218414961329249190003425284047041 : Int) * 1564689893027194140345171817223076025000000 * 62587595721087765613806872688923041 := rfl
  have hBridge21 : ((q11EdgeS000G034082E0U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = N3.frac (9053012775218414961329249190003425284047041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G034082E0LogArgument = N3.frac (9053012775218414961329249190003425284047041) (1564689893027194140345171817223076025000000) := rfl
  have hInt23 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9053012775218414961329249190003425284047041 : Int) * 1564689893027194140345171817223076025000000 = (9053012775218414961329249190003425284047041 : Int) * 1564689893027194140345171817223076025000000 := rfl
  have hBridge26 : ((q11EdgeS000G034082E0U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = q11EdgeS000G034082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G034082E0AtanArgument_exact : q11EdgeS000G034082E0U / q11EdgeS000G034082Y = q11EdgeS000G034082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G034082E0U = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hBridge2 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15152555585000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007868477294095732321 : Int) * 250175130101070929 * (75762777925000000000 : Int) = (3007868477294095732321 : Int) * 1250875650505354645000 * (15152555585000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G034082E0U / q11EdgeS000G034082Y) = N3.frac (3007868477294095732321) (75762777925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G034082E0AtanArgument = N3.frac (3007868477294095732321) (75762777925000000000) := rfl
  have hInt10 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007868477294095732321 : Int) * 75762777925000000000 = (3007868477294095732321 : Int) * 75762777925000000000 := rfl
  have hBridge13 : (q11EdgeS000G034082E0U / q11EdgeS000G034082Y) = q11EdgeS000G034082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G034082E0LogK : Int := 3
def q11EdgeS000G034082E0LogDown : Rat := ((397598465721 : Rat) / 549755813888)
def q11EdgeS000G034082E0LogUp : Rat := ((795196931443 : Rat) / 1099511627776)
def q11EdgeS000G034082E0LogY : Rat := ((-152157348167 : Rat) / 947354279609)
theorem q11EdgeS000G034082E0LogK_exact : logRed q11EdgeS000G034082E0LogArgument = q11EdgeS000G034082E0LogK := by
  have hBridge1 : q11EdgeS000G034082E0LogArgument = N3.frac (9053012775218414961329249190003425284047041) (1564689893027194140345171817223076025000000) := rfl
  have hInt2 : (1564689893027194140345171817223076025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (401197475411613368240690477611847556210561 : Int) * 9053012775218414961329249190003425284047041 + (-2321256043432235025307340985476862075817601 : Int) * 1564689893027194140345171817223076025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G034082E0LogArgument.num = (9053012775218414961329249190003425284047041 : Int) ∧ q11EdgeS000G034082E0LogArgument.den = (1564689893027194140345171817223076025000000 : Nat) := N3.canonical hInt2 (401197475411613368240690477611847556210561) (-2321256043432235025307340985476862075817601) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9053012775218414961329249190003425284047041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9053012775218414961329249190003425284047041 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9053012775218414961329249190003425284047041 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (9053012775218414961329249190003425284047041 : Int) * 1 * (6258759572108776561380687268892304100000000 : Int) = (9053012775218414961329249190003425284047041 : Int) * 1564689893027194140345171817223076025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G034082E0LogArgument / pow2z (2 : Int)) = N3.frac (9053012775218414961329249190003425284047041) (6258759572108776561380687268892304100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6258759572108776561380687268892304100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6258759572108776561380687268892304099999999 rfl
  have hInt41 : (4 : Int) * 6258759572108776561380687268892304100000000 < (9053012775218414961329249190003425284047041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2124000037220138638464998494441059452141122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G034082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G034082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G034082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9053012775218414961329249190003425284047041 : Int) - (Nat.log2 1564689893027194140345171817223076025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G034082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G034082E0LogDown_exact : rdn (q11EdgeS000G034082E0LogArgument / pow2z q11EdgeS000G034082E0LogK) = q11EdgeS000G034082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G034082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G034082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082E0LogArgument = N3.frac (9053012775218414961329249190003425284047041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12517519144217553122761374537784608200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9053012775218414961329249190003425284047041 : Int) * 1 * (12517519144217553122761374537784608200000000 : Int) = (9053012775218414961329249190003425284047041 : Int) * 1564689893027194140345171817223076025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082E0LogArgument / pow2z q11EdgeS000G034082E0LogK) = N3.frac (9053012775218414961329249190003425284047041) (12517519144217553122761374537784608200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12517519144217553122761374537784608200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795196931442 : Int) * 12517519144217553122761374537784608200000000 ≤ (9053012775218414961329249190003425284047041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9034526768285111532204115699926190466210816 rfl
  have hInt18 : (9053012775218414961329249190003425284047041 : Int) * 1099511627776 < ((795196931442 : Int)+1) * 12517519144217553122761374537784608200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3482992375932441590557258837858417733789183 rfl
  have hBridge19 : (rdn (q11EdgeS000G034082E0LogArgument / pow2z q11EdgeS000G034082E0LogK)) = N3.frac (795196931442) 1099511627776 := root129_rdn_cert (795196931442 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082E0LogDown = N3.frac (397598465721) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795196931442 : Int) * 549755813888 = (397598465721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G034082E0LogArgument / pow2z q11EdgeS000G034082E0LogK)) = q11EdgeS000G034082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082E0LogUp_exact : rup (q11EdgeS000G034082E0LogArgument / pow2z q11EdgeS000G034082E0LogK) = q11EdgeS000G034082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G034082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G034082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082E0LogArgument = N3.frac (9053012775218414961329249190003425284047041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12517519144217553122761374537784608200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9053012775218414961329249190003425284047041 : Int) * 1 * (12517519144217553122761374537784608200000000 : Int) = (9053012775218414961329249190003425284047041 : Int) * 1564689893027194140345171817223076025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082E0LogArgument / pow2z q11EdgeS000G034082E0LogK) = N3.frac (9053012775218414961329249190003425284047041) (12517519144217553122761374537784608200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12517519144217553122761374537784608200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795196931443 : Int)-1) * 12517519144217553122761374537784608200000000 < (9053012775218414961329249190003425284047041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9034526768285111532204115699926190466210815 rfl
  have hInt18 : (9053012775218414961329249190003425284047041 : Int) * 1099511627776 ≤ (795196931443 : Int) * 12517519144217553122761374537784608200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3482992375932441590557258837858417733789184 rfl
  have hBridge19 : (rup (q11EdgeS000G034082E0LogArgument / pow2z q11EdgeS000G034082E0LogK)) = N3.frac (795196931443) 1099511627776 := root129_rup_cert (795196931443 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082E0LogUp = N3.frac (795196931443) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795196931443 : Int) * 1099511627776 = (795196931443 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G034082E0LogArgument / pow2z q11EdgeS000G034082E0LogK)) = q11EdgeS000G034082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082E0LogY_exact : logCoordinate q11EdgeS000G034082E0LogDown = q11EdgeS000G034082E0LogY := by
  have hBridge1 : q11EdgeS000G034082E0LogDown = N3.frac (397598465721) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((397598465721 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-152157348167 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G034082E0LogDown - (1 : Rat)) = N3.frac (-152157348167) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((397598465721 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (947354279609 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G034082E0LogDown + (1 : Rat)) = N3.frac (947354279609) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-152157348167 : Int) * 549755813888 * (947354279609 : Int) = (-152157348167 : Int) * 549755813888 * (947354279609 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G034082E0LogDown - (1 : Rat)) / (q11EdgeS000G034082E0LogDown + (1 : Rat))) = N3.frac (-152157348167) (947354279609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G034082E0LogDown = ((q11EdgeS000G034082E0LogDown - (1 : Rat)) / (q11EdgeS000G034082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G034082E0LogDown = N3.frac (-152157348167) (947354279609) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G034082E0LogY = N3.frac (-152157348167) (947354279609) := rfl
  have hInt23 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-152157348167 : Int) * 947354279609 = (-152157348167 : Int) * 947354279609 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G034082E0LogDown = q11EdgeS000G034082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G034082E0LogH0 : Rat := ((185016990666563077484537872130541258106422842010670233147216124494699303273718643046202000765673709666313806193712114237828 : Rat) / 183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315)
def q11EdgeS000G034082E0LogH1 : Rat := ((69196416237953351711079258659626669672981613377485638911825101054296589170851183436127840248460617 : Rat) / 204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115)
def q11EdgeS000G034082E0LogH2 : Rat := ((46398671063269751689144634719828243995060573596086901718163667123813938208 : Rat) / 227711561758628803234823164129316151104207621072337030895680546823113159915)
def q11EdgeS000G034082E0LogH3 : Rat := ((7397753470203893860696994312154152088602870856205 : Rat) / 50744646899577744434339766394615446070226912050143)
def q11EdgeS000G034082E0LogH4 : Rat := ((916422560858116709950972 : Rat) / 8077321179841386178735929)
def q11EdgeS000G034082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082E0LogP1 : Rat := ((23151858601213658259889 : Rat) / 897480131093487353192881)
def q11EdgeS000G034082E0LogP2 : Rat := ((536008556690590848844817325762596795466292321 : Rat) / 805470585707583244989520101501832477305189080161)
def q11EdgeS000G034082E0LogP3 : Rat := ((12409594313541174495107900967074046598829832558765358582659463012369 : Rat) / 722893846852789851539121155966083019378436892293133431414858878803533841)
def q11EdgeS000G034082E0LogP4 : Rat := ((287305172845530343829165326239787545816913636541161285930920701045980734272850918623567041 : Rat) / 648782864440117206056488198641779991960921567614306111625450492696282745716232752243517283785921)
def q11EdgeS000G034082E0LogP5 : Rat := ((6651648737116968458475032920809483613725681546025968436775986249435632853700331246987937510484196118006192718449 : Rat) / 582269730228924624540333294197029626246406542282225809961996447309675252949594082628336837168596486792028430171025228401)
def q11EdgeS000G034082E0LogP6 : Rat := ((153998031026673453842956178158893869373215625362145583277641109638661682615176397480959828484248399770295607896295264066198795846992161 : Rat) / 522575513817624787945019154680691500692720568185082203636154686756588018490325181115505034607754794002969783030818332796002122070247429632213281)
theorem q11EdgeS000G034082E0LogH6_exact : hsum (q11EdgeS000G034082E0LogY ^ 2) 6 0 = q11EdgeS000G034082E0LogH6 := by
  have hBridge1 : q11EdgeS000G034082E0LogY = N3.frac (-152157348167) (947354279609) := rfl
  have hInt2 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152157348167 : Int) * (-152157348167 : Int) * (897480131093487353192881 : Int) = (23151858601213658259889 : Int) * 947354279609 * 947354279609 := rfl
  have hBridge6 : (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) = N3.frac (23151858601213658259889) (897480131093487353192881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E0LogY ^ 2) = (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) := pow_two q11EdgeS000G034082E0LogY
  have hBridge8 : (q11EdgeS000G034082E0LogY ^ 2) = N3.frac (23151858601213658259889) (897480131093487353192881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G034082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G034082E0LogH5_exact : hsum (q11EdgeS000G034082E0LogY ^ 2) 5 1 = q11EdgeS000G034082E0LogH5 := by
  have hBridge1 : q11EdgeS000G034082E0LogY = N3.frac (-152157348167) (947354279609) := rfl
  have hInt2 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152157348167 : Int) * (-152157348167 : Int) * (897480131093487353192881 : Int) = (23151858601213658259889 : Int) * 947354279609 * 947354279609 := rfl
  have hBridge6 : (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) = N3.frac (23151858601213658259889) (897480131093487353192881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E0LogY ^ 2) = (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) := pow_two q11EdgeS000G034082E0LogY
  have hBridge8 : (q11EdgeS000G034082E0LogY ^ 2) = N3.frac (23151858601213658259889) (897480131093487353192881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23151858601213658259889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 897480131093487353192881 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH6)) = q11EdgeS000G034082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082E0LogY ^ 2) 5 0 q11EdgeS000G034082E0LogH6 q11EdgeS000G034082E0LogH5 q11EdgeS000G034082E0LogH6_exact hBridge32
theorem q11EdgeS000G034082E0LogH4_exact : hsum (q11EdgeS000G034082E0LogY ^ 2) 4 2 = q11EdgeS000G034082E0LogH4 := by
  have hBridge1 : q11EdgeS000G034082E0LogY = N3.frac (-152157348167) (947354279609) := rfl
  have hInt2 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152157348167 : Int) * (-152157348167 : Int) * (897480131093487353192881 : Int) = (23151858601213658259889 : Int) * 947354279609 * 947354279609 := rfl
  have hBridge6 : (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) = N3.frac (23151858601213658259889) (897480131093487353192881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E0LogY ^ 2) = (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) := pow_two q11EdgeS000G034082E0LogY
  have hBridge8 : (q11EdgeS000G034082E0LogY ^ 2) = N3.frac (23151858601213658259889) (897480131093487353192881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082E0LogH4 = N3.frac (916422560858116709950972) (8077321179841386178735929) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23151858601213658259889 : Int) * (1 : Int) * (897480131093487353192881 : Int) = (2104714418292150750899 : Int) * 897480131093487353192881 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH5) = N3.frac (2104714418292150750899) (897480131093487353192881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8077321179841386178735929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 897480131093487353192881 + (2104714418292150750899 : Int) * 9) * (8077321179841386178735929 : Int) = (916422560858116709950972 : Int) * 9 * 897480131093487353192881 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH5)) = N3.frac (916422560858116709950972) (8077321179841386178735929) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8077321179841386178735929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8077321179841386178735929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (916422560858116709950972 : Int) * 8077321179841386178735929 = (916422560858116709950972 : Int) * 8077321179841386178735929 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH5)) = q11EdgeS000G034082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082E0LogY ^ 2) 4 1 q11EdgeS000G034082E0LogH5 q11EdgeS000G034082E0LogH4 q11EdgeS000G034082E0LogH5_exact hBridge32
theorem q11EdgeS000G034082E0LogH3_exact : hsum (q11EdgeS000G034082E0LogY ^ 2) 3 3 = q11EdgeS000G034082E0LogH3 := by
  have hBridge1 : q11EdgeS000G034082E0LogY = N3.frac (-152157348167) (947354279609) := rfl
  have hInt2 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152157348167 : Int) * (-152157348167 : Int) * (897480131093487353192881 : Int) = (23151858601213658259889 : Int) * 947354279609 * 947354279609 := rfl
  have hBridge6 : (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) = N3.frac (23151858601213658259889) (897480131093487353192881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E0LogY ^ 2) = (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) := pow_two q11EdgeS000G034082E0LogY
  have hBridge8 : (q11EdgeS000G034082E0LogY ^ 2) = N3.frac (23151858601213658259889) (897480131093487353192881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082E0LogH3 = N3.frac (7397753470203893860696994312154152088602870856205) (50744646899577744434339766394615446070226912050143) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082E0LogH4 = N3.frac (916422560858116709950972) (8077321179841386178735929) := rfl
  have hInt19 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8077321179841386178735929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7249235271368249204905680913516492295746701721449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23151858601213658259889 : Int) * (916422560858116709950972 : Int) * (7249235271368249204905680913516492295746701721449 : Int) = (21216885547949236541616199805379970408024162108 : Int) * 897480131093487353192881 * 8077321179841386178735929 := rfl
  have hBridge23 : ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH4) = N3.frac (21216885547949236541616199805379970408024162108) (7249235271368249204905680913516492295746701721449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7249235271368249204905680913516492295746701721449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50744646899577744434339766394615446070226912050143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7249235271368249204905680913516492295746701721449 + (21216885547949236541616199805379970408024162108 : Int) * 7) * (50744646899577744434339766394615446070226912050143 : Int) = (7397753470203893860696994312154152088602870856205 : Int) * 7 * 7249235271368249204905680913516492295746701721449 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH4)) = N3.frac (7397753470203893860696994312154152088602870856205) (50744646899577744434339766394615446070226912050143) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50744646899577744434339766394615446070226912050143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50744646899577744434339766394615446070226912050143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7397753470203893860696994312154152088602870856205 : Int) * 50744646899577744434339766394615446070226912050143 = (7397753470203893860696994312154152088602870856205 : Int) * 50744646899577744434339766394615446070226912050143 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH4)) = q11EdgeS000G034082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082E0LogY ^ 2) 3 2 q11EdgeS000G034082E0LogH4 q11EdgeS000G034082E0LogH3 q11EdgeS000G034082E0LogH4_exact hBridge32
theorem q11EdgeS000G034082E0LogH2_exact : hsum (q11EdgeS000G034082E0LogY ^ 2) 2 4 = q11EdgeS000G034082E0LogH2 := by
  have hBridge1 : q11EdgeS000G034082E0LogY = N3.frac (-152157348167) (947354279609) := rfl
  have hInt2 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152157348167 : Int) * (-152157348167 : Int) * (897480131093487353192881 : Int) = (23151858601213658259889 : Int) * 947354279609 * 947354279609 := rfl
  have hBridge6 : (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) = N3.frac (23151858601213658259889) (897480131093487353192881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E0LogY ^ 2) = (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) := pow_two q11EdgeS000G034082E0LogY
  have hBridge8 : (q11EdgeS000G034082E0LogY ^ 2) = N3.frac (23151858601213658259889) (897480131093487353192881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082E0LogH2 = N3.frac (46398671063269751689144634719828243995060573596086901718163667123813938208) (227711561758628803234823164129316151104207621072337030895680546823113159915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082E0LogH3 = N3.frac (7397753470203893860696994312154152088602870856205) (50744646899577744434339766394615446070226912050143) := rfl
  have hInt19 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50744646899577744434339766394615446070226912050143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45542312351725760646964632825863230220841524214467406179136109364622631983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23151858601213658259889 : Int) * (7397753470203893860696994312154152088602870856205 : Int) * (45542312351725760646964632825863230220841524214467406179136109364622631983 : Int) = (171271742308798208436000378793002754843809876323899107805511551838261245 : Int) * 897480131093487353192881 * 50744646899577744434339766394615446070226912050143 := rfl
  have hBridge23 : ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH3) = N3.frac (171271742308798208436000378793002754843809876323899107805511551838261245) (45542312351725760646964632825863230220841524214467406179136109364622631983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45542312351725760646964632825863230220841524214467406179136109364622631983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (227711561758628803234823164129316151104207621072337030895680546823113159915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45542312351725760646964632825863230220841524214467406179136109364622631983 + (171271742308798208436000378793002754843809876323899107805511551838261245 : Int) * 5) * (227711561758628803234823164129316151104207621072337030895680546823113159915 : Int) = (46398671063269751689144634719828243995060573596086901718163667123813938208 : Int) * 5 * 45542312351725760646964632825863230220841524214467406179136109364622631983 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH3)) = N3.frac (46398671063269751689144634719828243995060573596086901718163667123813938208) (227711561758628803234823164129316151104207621072337030895680546823113159915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (227711561758628803234823164129316151104207621072337030895680546823113159915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (227711561758628803234823164129316151104207621072337030895680546823113159915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46398671063269751689144634719828243995060573596086901718163667123813938208 : Int) * 227711561758628803234823164129316151104207621072337030895680546823113159915 = (46398671063269751689144634719828243995060573596086901718163667123813938208 : Int) * 227711561758628803234823164129316151104207621072337030895680546823113159915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH3)) = q11EdgeS000G034082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082E0LogY ^ 2) 2 3 q11EdgeS000G034082E0LogH3 q11EdgeS000G034082E0LogH2 q11EdgeS000G034082E0LogH3_exact hBridge32
theorem q11EdgeS000G034082E0LogH1_exact : hsum (q11EdgeS000G034082E0LogY ^ 2) 1 5 = q11EdgeS000G034082E0LogH1 := by
  have hBridge1 : q11EdgeS000G034082E0LogY = N3.frac (-152157348167) (947354279609) := rfl
  have hInt2 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152157348167 : Int) * (-152157348167 : Int) * (897480131093487353192881 : Int) = (23151858601213658259889 : Int) * 947354279609 * 947354279609 := rfl
  have hBridge6 : (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) = N3.frac (23151858601213658259889) (897480131093487353192881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E0LogY ^ 2) = (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) := pow_two q11EdgeS000G034082E0LogY
  have hBridge8 : (q11EdgeS000G034082E0LogY ^ 2) = N3.frac (23151858601213658259889) (897480131093487353192881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082E0LogH1 = N3.frac (69196416237953351711079258659626669672981613377485638911825101054296589170851183436127840248460617) (204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082E0LogH2 = N3.frac (46398671063269751689144634719828243995060573596086901718163667123813938208) (227711561758628803234823164129316151104207621072337030895680546823113159915) := rfl
  have hInt19 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (227711561758628803234823164129316151104207621072337030895680546823113159915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23151858601213658259889 : Int) * (46398671063269751689144634719828243995060573596086901718163667123813938208 : Int) * (204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115 : Int) = (1074215471741045075147997802239770517084848777983497191152799321186900870646744450558525450938912 : Int) * 897480131093487353192881 * 227711561758628803234823164129316151104207621072337030895680546823113159915 := rfl
  have hBridge23 : ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH2) = N3.frac (1074215471741045075147997802239770517084848777983497191152799321186900870646744450558525450938912) (204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115 + (1074215471741045075147997802239770517084848777983497191152799321186900870646744450558525450938912 : Int) * 3) * (204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115 : Int) = (69196416237953351711079258659626669672981613377485638911825101054296589170851183436127840248460617 : Int) * 3 * 204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH2)) = N3.frac (69196416237953351711079258659626669672981613377485638911825101054296589170851183436127840248460617) (204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69196416237953351711079258659626669672981613377485638911825101054296589170851183436127840248460617 : Int) * 204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115 = (69196416237953351711079258659626669672981613377485638911825101054296589170851183436127840248460617 : Int) * 204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH2)) = q11EdgeS000G034082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082E0LogY ^ 2) 1 4 q11EdgeS000G034082E0LogH2 q11EdgeS000G034082E0LogH1 q11EdgeS000G034082E0LogH2_exact hBridge32
theorem q11EdgeS000G034082E0LogH0_exact : hsum (q11EdgeS000G034082E0LogY ^ 2) 0 6 = q11EdgeS000G034082E0LogH0 := by
  have hBridge1 : q11EdgeS000G034082E0LogY = N3.frac (-152157348167) (947354279609) := rfl
  have hInt2 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152157348167 : Int) * (-152157348167 : Int) * (897480131093487353192881 : Int) = (23151858601213658259889 : Int) * 947354279609 * 947354279609 := rfl
  have hBridge6 : (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) = N3.frac (23151858601213658259889) (897480131093487353192881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E0LogY ^ 2) = (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) := pow_two q11EdgeS000G034082E0LogY
  have hBridge8 : (q11EdgeS000G034082E0LogY ^ 2) = N3.frac (23151858601213658259889) (897480131093487353192881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082E0LogH0 = N3.frac (185016990666563077484537872130541258106422842010670233147216124494699303273718643046202000765673709666313806193712114237828) (183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082E0LogH1 = N3.frac (69196416237953351711079258659626669672981613377485638911825101054296589170851183436127840248460617) (204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115) := rfl
  have hInt19 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23151858601213658259889 : Int) * (69196416237953351711079258659626669672981613377485638911825101054296589170851183436127840248460617 : Int) * (183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315 : Int) = (1602025644451820754332884458476925838804781191769103009187243592151598594596507018275897057565816326824850689839167291513 : Int) * 897480131093487353192881 * 204366602298636919907793782572160697467690293798506425162016905199329064900613316956707944392565115 := rfl
  have hBridge23 : ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH1) = N3.frac (1602025644451820754332884458476925838804781191769103009187243592151598594596507018275897057565816326824850689839167291513) (183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315 + (1602025644451820754332884458476925838804781191769103009187243592151598594596507018275897057565816326824850689839167291513 : Int) * 1) * (183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315 : Int) = (185016990666563077484537872130541258106422842010670233147216124494699303273718643046202000765673709666313806193712114237828 : Int) * 1 * 183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH1)) = N3.frac (185016990666563077484537872130541258106422842010670233147216124494699303273718643046202000765673709666313806193712114237828) (183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (185016990666563077484537872130541258106422842010670233147216124494699303273718643046202000765673709666313806193712114237828 : Int) * 183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315 = (185016990666563077484537872130541258106422842010670233147216124494699303273718643046202000765673709666313806193712114237828 : Int) * 183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082E0LogY ^ 2) * q11EdgeS000G034082E0LogH1)) = q11EdgeS000G034082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082E0LogY ^ 2) 0 5 q11EdgeS000G034082E0LogH1 q11EdgeS000G034082E0LogH0 q11EdgeS000G034082E0LogH1_exact hBridge32
theorem q11EdgeS000G034082E0LogP0_exact : (q11EdgeS000G034082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G034082E0LogP0 := by
  have hBridge1 : q11EdgeS000G034082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G034082E0LogP1_exact : (q11EdgeS000G034082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G034082E0LogP1 := by
  have hBridge1 : q11EdgeS000G034082E0LogP1 = N3.frac (23151858601213658259889) (897480131093487353192881) := rfl
  have hBridge2 : q11EdgeS000G034082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082E0LogY = N3.frac (-152157348167) (947354279609) := rfl
  have hInt4 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152157348167 : Int) * (-152157348167 : Int) * (897480131093487353192881 : Int) = (23151858601213658259889 : Int) * 947354279609 * 947354279609 := rfl
  have hBridge8 : (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) = N3.frac (23151858601213658259889) (897480131093487353192881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E0LogY ^ 2) = (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) := pow_two q11EdgeS000G034082E0LogY
  have hBridge10 : (q11EdgeS000G034082E0LogY ^ 2) = N3.frac (23151858601213658259889) (897480131093487353192881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23151858601213658259889 : Int) * (897480131093487353192881 : Int) = (23151858601213658259889 : Int) * 1 * 897480131093487353192881 := rfl
  have hBridge15 : (q11EdgeS000G034082E0LogP0 * (q11EdgeS000G034082E0LogY ^ 2)) = N3.frac (23151858601213658259889) (897480131093487353192881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23151858601213658259889 : Int) * 897480131093487353192881 = (23151858601213658259889 : Int) * 897480131093487353192881 := rfl
  have hBridge19 : (q11EdgeS000G034082E0LogP0 * (q11EdgeS000G034082E0LogY ^ 2)) = q11EdgeS000G034082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E0LogY ^ 2) 0 q11EdgeS000G034082E0LogP0 q11EdgeS000G034082E0LogP1 q11EdgeS000G034082E0LogP0_exact hBridge19
theorem q11EdgeS000G034082E0LogP2_exact : (q11EdgeS000G034082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G034082E0LogP2 := by
  have hBridge1 : q11EdgeS000G034082E0LogP2 = N3.frac (536008556690590848844817325762596795466292321) (805470585707583244989520101501832477305189080161) := rfl
  have hBridge2 : q11EdgeS000G034082E0LogP1 = N3.frac (23151858601213658259889) (897480131093487353192881) := rfl
  have hBridge3 : q11EdgeS000G034082E0LogY = N3.frac (-152157348167) (947354279609) := rfl
  have hInt4 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152157348167 : Int) * (-152157348167 : Int) * (897480131093487353192881 : Int) = (23151858601213658259889 : Int) * 947354279609 * 947354279609 := rfl
  have hBridge8 : (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) = N3.frac (23151858601213658259889) (897480131093487353192881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E0LogY ^ 2) = (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) := pow_two q11EdgeS000G034082E0LogY
  have hBridge10 : (q11EdgeS000G034082E0LogY ^ 2) = N3.frac (23151858601213658259889) (897480131093487353192881) := hBridge9.trans hBridge8
  have hInt11 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (805470585707583244989520101501832477305189080161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23151858601213658259889 : Int) * (23151858601213658259889 : Int) * (805470585707583244989520101501832477305189080161 : Int) = (536008556690590848844817325762596795466292321 : Int) * 897480131093487353192881 * 897480131093487353192881 := rfl
  have hBridge15 : (q11EdgeS000G034082E0LogP1 * (q11EdgeS000G034082E0LogY ^ 2)) = N3.frac (536008556690590848844817325762596795466292321) (805470585707583244989520101501832477305189080161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (805470585707583244989520101501832477305189080161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (805470585707583244989520101501832477305189080161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (536008556690590848844817325762596795466292321 : Int) * 805470585707583244989520101501832477305189080161 = (536008556690590848844817325762596795466292321 : Int) * 805470585707583244989520101501832477305189080161 := rfl
  have hBridge19 : (q11EdgeS000G034082E0LogP1 * (q11EdgeS000G034082E0LogY ^ 2)) = q11EdgeS000G034082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E0LogY ^ 2) 1 q11EdgeS000G034082E0LogP1 q11EdgeS000G034082E0LogP2 q11EdgeS000G034082E0LogP1_exact hBridge19
theorem q11EdgeS000G034082E0LogP3_exact : (q11EdgeS000G034082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G034082E0LogP3 := by
  have hBridge1 : q11EdgeS000G034082E0LogP3 = N3.frac (12409594313541174495107900967074046598829832558765358582659463012369) (722893846852789851539121155966083019378436892293133431414858878803533841) := rfl
  have hBridge2 : q11EdgeS000G034082E0LogP2 = N3.frac (536008556690590848844817325762596795466292321) (805470585707583244989520101501832477305189080161) := rfl
  have hBridge3 : q11EdgeS000G034082E0LogY = N3.frac (-152157348167) (947354279609) := rfl
  have hInt4 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152157348167 : Int) * (-152157348167 : Int) * (897480131093487353192881 : Int) = (23151858601213658259889 : Int) * 947354279609 * 947354279609 := rfl
  have hBridge8 : (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) = N3.frac (23151858601213658259889) (897480131093487353192881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E0LogY ^ 2) = (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) := pow_two q11EdgeS000G034082E0LogY
  have hBridge10 : (q11EdgeS000G034082E0LogY ^ 2) = N3.frac (23151858601213658259889) (897480131093487353192881) := hBridge9.trans hBridge8
  have hInt11 : (805470585707583244989520101501832477305189080161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (722893846852789851539121155966083019378436892293133431414858878803533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (536008556690590848844817325762596795466292321 : Int) * (23151858601213658259889 : Int) * (722893846852789851539121155966083019378436892293133431414858878803533841 : Int) = (12409594313541174495107900967074046598829832558765358582659463012369 : Int) * 805470585707583244989520101501832477305189080161 * 897480131093487353192881 := rfl
  have hBridge15 : (q11EdgeS000G034082E0LogP2 * (q11EdgeS000G034082E0LogY ^ 2)) = N3.frac (12409594313541174495107900967074046598829832558765358582659463012369) (722893846852789851539121155966083019378436892293133431414858878803533841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (722893846852789851539121155966083019378436892293133431414858878803533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (722893846852789851539121155966083019378436892293133431414858878803533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12409594313541174495107900967074046598829832558765358582659463012369 : Int) * 722893846852789851539121155966083019378436892293133431414858878803533841 = (12409594313541174495107900967074046598829832558765358582659463012369 : Int) * 722893846852789851539121155966083019378436892293133431414858878803533841 := rfl
  have hBridge19 : (q11EdgeS000G034082E0LogP2 * (q11EdgeS000G034082E0LogY ^ 2)) = q11EdgeS000G034082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E0LogY ^ 2) 2 q11EdgeS000G034082E0LogP2 q11EdgeS000G034082E0LogP3 q11EdgeS000G034082E0LogP2_exact hBridge19
theorem q11EdgeS000G034082E0LogP4_exact : (q11EdgeS000G034082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G034082E0LogP4 := by
  have hBridge1 : q11EdgeS000G034082E0LogP4 = N3.frac (287305172845530343829165326239787545816913636541161285930920701045980734272850918623567041) (648782864440117206056488198641779991960921567614306111625450492696282745716232752243517283785921) := rfl
  have hBridge2 : q11EdgeS000G034082E0LogP3 = N3.frac (12409594313541174495107900967074046598829832558765358582659463012369) (722893846852789851539121155966083019378436892293133431414858878803533841) := rfl
  have hBridge3 : q11EdgeS000G034082E0LogY = N3.frac (-152157348167) (947354279609) := rfl
  have hInt4 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152157348167 : Int) * (-152157348167 : Int) * (897480131093487353192881 : Int) = (23151858601213658259889 : Int) * 947354279609 * 947354279609 := rfl
  have hBridge8 : (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) = N3.frac (23151858601213658259889) (897480131093487353192881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E0LogY ^ 2) = (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) := pow_two q11EdgeS000G034082E0LogY
  have hBridge10 : (q11EdgeS000G034082E0LogY ^ 2) = N3.frac (23151858601213658259889) (897480131093487353192881) := hBridge9.trans hBridge8
  have hInt11 : (722893846852789851539121155966083019378436892293133431414858878803533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (648782864440117206056488198641779991960921567614306111625450492696282745716232752243517283785921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12409594313541174495107900967074046598829832558765358582659463012369 : Int) * (23151858601213658259889 : Int) * (648782864440117206056488198641779991960921567614306111625450492696282745716232752243517283785921 : Int) = (287305172845530343829165326239787545816913636541161285930920701045980734272850918623567041 : Int) * 722893846852789851539121155966083019378436892293133431414858878803533841 * 897480131093487353192881 := rfl
  have hBridge15 : (q11EdgeS000G034082E0LogP3 * (q11EdgeS000G034082E0LogY ^ 2)) = N3.frac (287305172845530343829165326239787545816913636541161285930920701045980734272850918623567041) (648782864440117206056488198641779991960921567614306111625450492696282745716232752243517283785921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (648782864440117206056488198641779991960921567614306111625450492696282745716232752243517283785921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (648782864440117206056488198641779991960921567614306111625450492696282745716232752243517283785921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (287305172845530343829165326239787545816913636541161285930920701045980734272850918623567041 : Int) * 648782864440117206056488198641779991960921567614306111625450492696282745716232752243517283785921 = (287305172845530343829165326239787545816913636541161285930920701045980734272850918623567041 : Int) * 648782864440117206056488198641779991960921567614306111625450492696282745716232752243517283785921 := rfl
  have hBridge19 : (q11EdgeS000G034082E0LogP3 * (q11EdgeS000G034082E0LogY ^ 2)) = q11EdgeS000G034082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E0LogY ^ 2) 3 q11EdgeS000G034082E0LogP3 q11EdgeS000G034082E0LogP4 q11EdgeS000G034082E0LogP3_exact hBridge19
theorem q11EdgeS000G034082E0LogP5_exact : (q11EdgeS000G034082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G034082E0LogP5 := by
  have hBridge1 : q11EdgeS000G034082E0LogP5 = N3.frac (6651648737116968458475032920809483613725681546025968436775986249435632853700331246987937510484196118006192718449) (582269730228924624540333294197029626246406542282225809961996447309675252949594082628336837168596486792028430171025228401) := rfl
  have hBridge2 : q11EdgeS000G034082E0LogP4 = N3.frac (287305172845530343829165326239787545816913636541161285930920701045980734272850918623567041) (648782864440117206056488198641779991960921567614306111625450492696282745716232752243517283785921) := rfl
  have hBridge3 : q11EdgeS000G034082E0LogY = N3.frac (-152157348167) (947354279609) := rfl
  have hInt4 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152157348167 : Int) * (-152157348167 : Int) * (897480131093487353192881 : Int) = (23151858601213658259889 : Int) * 947354279609 * 947354279609 := rfl
  have hBridge8 : (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) = N3.frac (23151858601213658259889) (897480131093487353192881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E0LogY ^ 2) = (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) := pow_two q11EdgeS000G034082E0LogY
  have hBridge10 : (q11EdgeS000G034082E0LogY ^ 2) = N3.frac (23151858601213658259889) (897480131093487353192881) := hBridge9.trans hBridge8
  have hInt11 : (648782864440117206056488198641779991960921567614306111625450492696282745716232752243517283785921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (582269730228924624540333294197029626246406542282225809961996447309675252949594082628336837168596486792028430171025228401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (287305172845530343829165326239787545816913636541161285930920701045980734272850918623567041 : Int) * (23151858601213658259889 : Int) * (582269730228924624540333294197029626246406542282225809961996447309675252949594082628336837168596486792028430171025228401 : Int) = (6651648737116968458475032920809483613725681546025968436775986249435632853700331246987937510484196118006192718449 : Int) * 648782864440117206056488198641779991960921567614306111625450492696282745716232752243517283785921 * 897480131093487353192881 := rfl
  have hBridge15 : (q11EdgeS000G034082E0LogP4 * (q11EdgeS000G034082E0LogY ^ 2)) = N3.frac (6651648737116968458475032920809483613725681546025968436775986249435632853700331246987937510484196118006192718449) (582269730228924624540333294197029626246406542282225809961996447309675252949594082628336837168596486792028430171025228401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (582269730228924624540333294197029626246406542282225809961996447309675252949594082628336837168596486792028430171025228401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (582269730228924624540333294197029626246406542282225809961996447309675252949594082628336837168596486792028430171025228401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6651648737116968458475032920809483613725681546025968436775986249435632853700331246987937510484196118006192718449 : Int) * 582269730228924624540333294197029626246406542282225809961996447309675252949594082628336837168596486792028430171025228401 = (6651648737116968458475032920809483613725681546025968436775986249435632853700331246987937510484196118006192718449 : Int) * 582269730228924624540333294197029626246406542282225809961996447309675252949594082628336837168596486792028430171025228401 := rfl
  have hBridge19 : (q11EdgeS000G034082E0LogP4 * (q11EdgeS000G034082E0LogY ^ 2)) = q11EdgeS000G034082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E0LogY ^ 2) 4 q11EdgeS000G034082E0LogP4 q11EdgeS000G034082E0LogP5 q11EdgeS000G034082E0LogP4_exact hBridge19
theorem q11EdgeS000G034082E0LogP6_exact : (q11EdgeS000G034082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G034082E0LogP6 := by
  have hBridge1 : q11EdgeS000G034082E0LogP6 = N3.frac (153998031026673453842956178158893869373215625362145583277641109638661682615176397480959828484248399770295607896295264066198795846992161) (522575513817624787945019154680691500692720568185082203636154686756588018490325181115505034607754794002969783030818332796002122070247429632213281) := rfl
  have hBridge2 : q11EdgeS000G034082E0LogP5 = N3.frac (6651648737116968458475032920809483613725681546025968436775986249435632853700331246987937510484196118006192718449) (582269730228924624540333294197029626246406542282225809961996447309675252949594082628336837168596486792028430171025228401) := rfl
  have hBridge3 : q11EdgeS000G034082E0LogY = N3.frac (-152157348167) (947354279609) := rfl
  have hInt4 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152157348167 : Int) * (-152157348167 : Int) * (897480131093487353192881 : Int) = (23151858601213658259889 : Int) * 947354279609 * 947354279609 := rfl
  have hBridge8 : (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) = N3.frac (23151858601213658259889) (897480131093487353192881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E0LogY ^ 2) = (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) := pow_two q11EdgeS000G034082E0LogY
  have hBridge10 : (q11EdgeS000G034082E0LogY ^ 2) = N3.frac (23151858601213658259889) (897480131093487353192881) := hBridge9.trans hBridge8
  have hInt11 : (582269730228924624540333294197029626246406542282225809961996447309675252949594082628336837168596486792028430171025228401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (522575513817624787945019154680691500692720568185082203636154686756588018490325181115505034607754794002969783030818332796002122070247429632213281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6651648737116968458475032920809483613725681546025968436775986249435632853700331246987937510484196118006192718449 : Int) * (23151858601213658259889 : Int) * (522575513817624787945019154680691500692720568185082203636154686756588018490325181115505034607754794002969783030818332796002122070247429632213281 : Int) = (153998031026673453842956178158893869373215625362145583277641109638661682615176397480959828484248399770295607896295264066198795846992161 : Int) * 582269730228924624540333294197029626246406542282225809961996447309675252949594082628336837168596486792028430171025228401 * 897480131093487353192881 := rfl
  have hBridge15 : (q11EdgeS000G034082E0LogP5 * (q11EdgeS000G034082E0LogY ^ 2)) = N3.frac (153998031026673453842956178158893869373215625362145583277641109638661682615176397480959828484248399770295607896295264066198795846992161) (522575513817624787945019154680691500692720568185082203636154686756588018490325181115505034607754794002969783030818332796002122070247429632213281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (522575513817624787945019154680691500692720568185082203636154686756588018490325181115505034607754794002969783030818332796002122070247429632213281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (522575513817624787945019154680691500692720568185082203636154686756588018490325181115505034607754794002969783030818332796002122070247429632213281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153998031026673453842956178158893869373215625362145583277641109638661682615176397480959828484248399770295607896295264066198795846992161 : Int) * 522575513817624787945019154680691500692720568185082203636154686756588018490325181115505034607754794002969783030818332796002122070247429632213281 = (153998031026673453842956178158893869373215625362145583277641109638661682615176397480959828484248399770295607896295264066198795846992161 : Int) * 522575513817624787945019154680691500692720568185082203636154686756588018490325181115505034607754794002969783030818332796002122070247429632213281 := rfl
  have hBridge19 : (q11EdgeS000G034082E0LogP5 * (q11EdgeS000G034082E0LogY ^ 2)) = q11EdgeS000G034082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E0LogY ^ 2) 5 q11EdgeS000G034082E0LogP5 q11EdgeS000G034082E0LogP6 q11EdgeS000G034082E0LogP5_exact hBridge19
def q11EdgeS000G034082E0LogPositive : QI := ⟨((965046827211 : Rat) / 549755813888), ((965046827319 : Rat) / 549755813888)⟩
theorem q11EdgeS000G034082E0LogPositive_exact : logPos q11EdgeS000G034082E0LogArgument q11EdgeS000G034082E0LogK = q11EdgeS000G034082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G034082E0LogArgument q11EdgeS000G034082E0LogK q11EdgeS000G034082E0LogDown q11EdgeS000G034082E0LogUp q11EdgeS000G034082E0LogY q11EdgeS000G034082E0LogH0 q11EdgeS000G034082E0LogP6 q11EdgeS000G034082E0LogPositive
    q11EdgeS000G034082E0LogDown_exact q11EdgeS000G034082E0LogUp_exact q11EdgeS000G034082E0LogY_exact q11EdgeS000G034082E0LogH0_exact q11EdgeS000G034082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082E0LogDown = N3.frac (397598465721) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G034082E0LogUp = N3.frac (795196931443) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082E0LogY = N3.frac (-152157348167) (947354279609) := rfl
  have hBridge7 : q11EdgeS000G034082E0LogH0 = N3.frac (185016990666563077484537872130541258106422842010670233147216124494699303273718643046202000765673709666313806193712114237828) (183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315) := rfl
  have hBridge8 : q11EdgeS000G034082E0LogP6 = N3.frac (153998031026673453842956178158893869373215625362145583277641109638661682615176397480959828484248399770295607896295264066198795846992161) (522575513817624787945019154680691500692720568185082203636154686756588018490325181115505034607754794002969783030818332796002122070247429632213281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (397598465721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397598465720 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G034082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (947354279609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947354279608 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-152157348167 : Int) * 1 < (0 : Int) * 947354279609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152157348166 rfl
  have hBridge16 : q11EdgeS000G034082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G034082E0LogY) = N3.frac (152157348167) (947354279609) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-152157348167) (947354279609))
  have hInt18 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (173758952058032142375892998966967231429292921405447628752908309202669538499046229679261238684680776907078168713583411263790123222190835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-152157348167 : Int) * (185016990666563077484537872130541258106422842010670233147216124494699303273718643046202000765673709666313806193712114237828 : Int) * (173758952058032142375892998966967231429292921405447628752908309202669538499046229679261238684680776907078168713583411263790123222190835 : Int) = (-28151694665662827586081827568864092283857191510739184994004028021536378834191530470779751297514615224015783200495615212250872837861276 : Int) * 947354279609 * 183414965022111256730204987672064332267618060818901130138028880902547704679122136027926103708107893339488955503872946946315 := rfl
  have hBridge22 : (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogH0) = N3.frac (-28151694665662827586081827568864092283857191510739184994004028021536378834191530470779751297514615224015783200495615212250872837861276) (173758952058032142375892998966967231429292921405447628752908309202669538499046229679261238684680776907078168713583411263790123222190835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (173758952058032142375892998966967231429292921405447628752908309202669538499046229679261238684680776907078168713583411263790123222190835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173758952058032142375892998966967231429292921405447628752908309202669538499046229679261238684680776907078168713583411263790123222190835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-28151694665662827586081827568864092283857191510739184994004028021536378834191530470779751297514615224015783200495615212250872837861276 : Int) * (173758952058032142375892998966967231429292921405447628752908309202669538499046229679261238684680776907078168713583411263790123222190835 : Int) = (-56303389331325655172163655137728184567714383021478369988008056043072757668383060941559502595029230448031566400991230424501745675722552 : Int) * 1 * 173758952058032142375892998966967231429292921405447628752908309202669538499046229679261238684680776907078168713583411263790123222190835 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogH0)) = N3.frac (-56303389331325655172163655137728184567714383021478369988008056043072757668383060941559502595029230448031566400991230424501745675722552) (173758952058032142375892998966967231429292921405447628752908309202669538499046229679261238684680776907078168713583411263790123222190835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (522575513817624787945019154680691500692720568185082203636154686756588018490325181115505034607754794002969783030818332796002122070247429632213281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (495064149433998956391115008782232637060721418343315715606175563619176494991702783691831723081042156757599632209755934311707009109094533391609332641997287129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152157348167 : Int) * (153998031026673453842956178158893869373215625362145583277641109638661682615176397480959828484248399770295607896295264066198795846992161 : Int) * (495064149433998956391115008782232637060721418343315715606175563619176494991702783691831723081042156757599632209755934311707009109094533391609332641997287129 : Int) = (23431932023958021180199087340646495529822187972592620976917331345762065205599446189631186376018387639161471635187512923953814315926939900996718887 : Int) * 947354279609 * 522575513817624787945019154680691500692720568185082203636154686756588018490325181115505034607754794002969783030818332796002122070247429632213281 := rfl
  have hBridge32 : ((-q11EdgeS000G034082E0LogY) * q11EdgeS000G034082E0LogP6) = N3.frac (23431932023958021180199087340646495529822187972592620976917331345762065205599446189631186376018387639161471635187512923953814315926939900996718887) (495064149433998956391115008782232637060721418343315715606175563619176494991702783691831723081042156757599632209755934311707009109094533391609332641997287129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (947354279609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-152157348167 : Int) * (-152157348167 : Int) * (897480131093487353192881 : Int) = (23151858601213658259889 : Int) * 947354279609 * 947354279609 := rfl
  have hBridge37 : (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) = N3.frac (23151858601213658259889) (897480131093487353192881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G034082E0LogY ^ 2) = (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogY) := pow_two q11EdgeS000G034082E0LogY
  have hBridge39 : (q11EdgeS000G034082E0LogY ^ 2) = N3.frac (23151858601213658259889) (897480131093487353192881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 897480131093487353192881 - (23151858601213658259889 : Int) * 1) * (897480131093487353192881 : Int) = (874328272492273694932992 : Int) * 1 * 897480131093487353192881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G034082E0LogY ^ 2)) = N3.frac (874328272492273694932992) (897480131093487353192881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (495064149433998956391115008782232637060721418343315715606175563619176494991702783691831723081042156757599632209755934311707009109094533391609332641997287129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (897480131093487353192881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (482293220263387454353220944572471594495155790600306203327041505451612495374077210290163028825526989282603075180973965605125597561574511939416697662580195328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (874328272492273694932992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (23431932023958021180199087340646495529822187972592620976917331345762065205599446189631186376018387639161471635187512923953814315926939900996718887 : Int) * 897480131093487353192881 * (482293220263387454353220944572471594495155790600306203327041505451612495374077210290163028825526989282603075180973965605125597561574511939416697662580195328 : Int) = (23431932023958021180199087340646495529822187972592620976917331345762065205599446189631186376018387639161471635187512923953814315926939900996718887 : Int) * 495064149433998956391115008782232637060721418343315715606175563619176494991702783691831723081042156757599632209755934311707009109094533391609332641997287129 * (874328272492273694932992 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G034082E0LogY) * q11EdgeS000G034082E0LogP6) / ((1 : Rat) - (q11EdgeS000G034082E0LogY ^ 2))) = N3.frac (23431932023958021180199087340646495529822187972592620976917331345762065205599446189631186376018387639161471635187512923953814315926939900996718887) (482293220263387454353220944572471594495155790600306203327041505451612495374077210290163028825526989282603075180973965605125597561574511939416697662580195328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (482293220263387454353220944572471594495155790600306203327041505451612495374077210290163028825526989282603075180973965605125597561574511939416697662580195328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (241146610131693727176610472286235797247577895300153101663520752725806247687038605145081514412763494641301537590486982802562798780787255969708348831290097664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (23431932023958021180199087340646495529822187972592620976917331345762065205599446189631186376018387639161471635187512923953814315926939900996718887 : Int) * (241146610131693727176610472286235797247577895300153101663520752725806247687038605145081514412763494641301537590486982802562798780787255969708348831290097664 : Int) = (23431932023958021180199087340646495529822187972592620976917331345762065205599446189631186376018387639161471635187512923953814315926939900996718887 : Int) * 1 * 482293220263387454353220944572471594495155790600306203327041505451612495374077210290163028825526989282603075180973965605125597561574511939416697662580195328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G034082E0LogY) * q11EdgeS000G034082E0LogP6) / ((1 : Rat) - (q11EdgeS000G034082E0LogY ^ 2)))) = N3.frac (23431932023958021180199087340646495529822187972592620976917331345762065205599446189631186376018387639161471635187512923953814315926939900996718887) (241146610131693727176610472286235797247577895300153101663520752725806247687038605145081514412763494641301537590486982802562798780787255969708348831290097664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G034082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G034082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G034082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G034082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795196931443 : Int) * 549755813888 - (397598465721 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G034082E0LogUp - q11EdgeS000G034082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795196931442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (397598465721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (795196931442 : Int) = (1 : Int) * 1099511627776 * (397598465721 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G034082E0LogUp - q11EdgeS000G034082E0LogDown) / q11EdgeS000G034082E0LogDown) = N3.frac (1) (795196931442) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (173758952058032142375892998966967231429292921405447628752908309202669538499046229679261238684680776907078168713583411263790123222190835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (241146610131693727176610472286235797247577895300153101663520752725806247687038605145081514412763494641301537590486982802562798780787255969708348831290097664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-56303389331325655172163655137728184567714383021478369988008056043072757668383060941559502595029230448031566400991230424501745675722552 : Int) * 241146610131693727176610472286235797247577895300153101663520752725806247687038605145081514412763494641301537590486982802562798780787255969708348831290097664 - (23431932023958021180199087340646495529822187972592620976917331345762065205599446189631186376018387639161471635187512923953814315926939900996718887 : Int) * 173758952058032142375892998966967231429292921405447628752908309202669538499046229679261238684680776907078168713583411263790123222190835) * (25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720 : Int) = (-8204607524046665039070291074813770800162153466637524563806685292791248225372712256425393121304622253542319703545822451561446060332857795012885938543126022399 : Int) * 173758952058032142375892998966967231429292921405447628752908309202669538499046229679261238684680776907078168713583411263790123222190835 * 241146610131693727176610472286235797247577895300153101663520752725806247687038605145081514412763494641301537590486982802562798780787255969708348831290097664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082E0LogY) * q11EdgeS000G034082E0LogP6) / ((1 : Rat) - (q11EdgeS000G034082E0LogY ^ 2))))) = N3.frac (-8204607524046665039070291074813770800162153466637524563806685292791248225372712256425393121304622253542319703545822451561446060332857795012885938543126022399) (25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G034082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2414740949995788703302774390225864287471359158183677260844200042363134003366380075476985837301270192845979828548539466311368357847467601472795164803072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8204607524046665039070291074813770800162153466637524563806685292791248225372712256425393121304622253542319703545822451561446060332857795012885938543126022399 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720) * (2414740949995788703302774390225864287471359158183677260844200042363134003366380075476985837301270192845979828548539466311368357847467601472795164803072000000000000000000000 : Int) = (4238860296628996595946358476355684484642290152284926276802629140098836517007661320764747722594086018276765641543299939269168004500507687505945155407343370956801781668027697 : Int) * 25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082E0LogY) * q11EdgeS000G034082E0LogP6) / ((1 : Rat) - (q11EdgeS000G034082E0LogY ^ 2))))) + ((q11EdgeS000G034082E0LogK : Rat) * L2.lo)) = N3.frac (4238860296628996595946358476355684484642290152284926276802629140098836517007661320764747722594086018276765641543299939269168004500507687505945155407343370956801781668027697) (2414740949995788703302774390225864287471359158183677260844200042363134003366380075476985837301270192845979828548539466311368357847467601472795164803072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (173758952058032142375892998966967231429292921405447628752908309202669538499046229679261238684680776907078168713583411263790123222190835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (241146610131693727176610472286235797247577895300153101663520752725806247687038605145081514412763494641301537590486982802562798780787255969708348831290097664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-56303389331325655172163655137728184567714383021478369988008056043072757668383060941559502595029230448031566400991230424501745675722552 : Int) * 241146610131693727176610472286235797247577895300153101663520752725806247687038605145081514412763494641301537590486982802562798780787255969708348831290097664 + (23431932023958021180199087340646495529822187972592620976917331345762065205599446189631186376018387639161471635187512923953814315926939900996718887 : Int) * 173758952058032142375892998966967231429292921405447628752908309202669538499046229679261238684680776907078168713583411263790123222190835) * (25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720 : Int) = (-8204607519125959314039106626971962458626389405374865089562234887638608642762678563249509421482073114578458299321913408172068346302556788668228559333815056129 : Int) * 173758952058032142375892998966967231429292921405447628752908309202669538499046229679261238684680776907078168713583411263790123222190835 * 241146610131693727176610472286235797247577895300153101663520752725806247687038605145081514412763494641301537590486982802562798780787255969708348831290097664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082E0LogY) * q11EdgeS000G034082E0LogP6) / ((1 : Rat) - (q11EdgeS000G034082E0LogY ^ 2))))) = N3.frac (-8204607519125959314039106626971962458626389405374865089562234887638608642762678563249509421482073114578458299321913408172068346302556788668228559333815056129) (25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795196931442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8204607519125959314039106626971962458626389405374865089562234887638608642762678563249509421482073114578458299321913408172068346302556788668228559333815056129 : Int) * 795196931442 + (1 : Int) * 25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720) * (25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720 : Int) = (-8204607519094117649336110149292121342067094000861052761718365194977937050105094712422893251512386433422569062286573770175677470895790000049684782147855283969 : Int) * 25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720 * 795196931442 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082E0LogY) * q11EdgeS000G034082E0LogP6) / ((1 : Rat) - (q11EdgeS000G034082E0LogY ^ 2))))) + ((q11EdgeS000G034082E0LogUp - q11EdgeS000G034082E0LogDown) / q11EdgeS000G034082E0LogDown)) = N3.frac (-8204607519094117649336110149292121342067094000861052761718365194977937050105094712422893251512386433422569062286573770175677470895790000049684782147855283969) (25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G034082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2414740949995788703302774390225864287471359158183677260844200042363134003366380075476985837301270192845979828548539466311368357847467601472795164803072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8204607519094117649336110149292121342067094000861052761718365194977937050105094712422893251512386433422569062286573770175677470895790000049684782147855283969 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720) * (2414740949995788703302774390225864287471359158183677260844200042363134003366380075476985837301270192845979828548539466311368357847467601472795164803072000000000000000000000 : Int) = (4238860297101308320591032978510333549865573134591085875937198988620341815840709815209702483890706671499846402336916156138310400834018200291476050450832705450482557299155663 : Int) * 25320394063827841353544099590054758710995679006516075674669679036209656007139053540233559013340166937336661447001133194269093871982661876819376627285460254720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082E0LogY) * q11EdgeS000G034082E0LogP6) / ((1 : Rat) - (q11EdgeS000G034082E0LogY ^ 2))))) + ((q11EdgeS000G034082E0LogUp - q11EdgeS000G034082E0LogDown) / q11EdgeS000G034082E0LogDown)) + ((q11EdgeS000G034082E0LogK : Rat) * L2.hi)) = N3.frac (4238860297101308320591032978510333549865573134591085875937198988620341815840709815209702483890706671499846402336916156138310400834018200291476050450832705450482557299155663) (2414740949995788703302774390225864287471359158183677260844200042363134003366380075476985837301270192845979828548539466311368357847467601472795164803072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2414740949995788703302774390225864287471359158183677260844200042363134003366380075476985837301270192845979828548539466311368357847467601472795164803072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930093654422 : Int) * 2414740949995788703302774390225864287471359158183677260844200042363134003366380075476985837301270192845979828548539466311368357847467601472795164803072000000000000000000000 ≤ (4238860296628996595946358476355684484642290152284926276802629140098836517007661320764747722594086018276765641543299939269168004500507687505945155407343370956801781668027697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1782468902747047555022775470695371149283004062408925958654371012496637406178058153066302573931189139195102468842346116375136723188966449496411692491745540790089583922511872 rfl
  have hInt115 : (4238860296628996595946358476355684484642290152284926276802629140098836517007661320764747722594086018276765641543299939269168004500507687505945155407343370956801781668027697 : Int) * 1099511627776 < ((1930093654422 : Int)+1) * 2414740949995788703302774390225864287471359158183677260844200042363134003366380075476985837301270192845979828548539466311368357847467601472795164803072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632272047248741148279998919530493138188355095774751302189829029866496597188321922410683263370081053650877359706193349936231634658501151976383472311326459209910416077488127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082E0LogY) * q11EdgeS000G034082E0LogP6) / ((1 : Rat) - (q11EdgeS000G034082E0LogY ^ 2))))) + ((q11EdgeS000G034082E0LogK : Rat) * L2.lo))) = N3.frac (1930093654422) 1099511627776 := root129_rdn_cert (1930093654422 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2414740949995788703302774390225864287471359158183677260844200042363134003366380075476985837301270192845979828548539466311368357847467601472795164803072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930093654638 : Int)-1) * 2414740949995788703302774390225864287471359158183677260844200042363134003366380075476985837301270192845979828548539466311368357847467601472795164803072000000000000000000000 < (4238860297101308320591032978510333549865573134591085875937198988620341815840709815209702483890706671499846402336916156138310400834018200291476050450832705450482557299155663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1925397835408433418666894561823214113066132288616849898601399966157290073924645149443246347448045831006887530128147437222417875210966522450619739873159940689833215538495487 rfl
  have hInt119 : (4238860297101308320591032978510333549865573134591085875937198988620341815840709815209702483890706671499846402336916156138310400834018200291476050450832705450482557299155663 : Int) * 1099511627776 ≤ (1930093654638 : Int) * 2414740949995788703302774390225864287471359158183677260844200042363134003366380075476985837301270192845979828548539466311368357847467601472795164803072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 489343114587355284635879828402650174405226869566827362242800076205843929441734926033739489853224361839092298420392029088950482636501079022175424929912059310166784461504512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082E0LogY) * q11EdgeS000G034082E0LogP6) / ((1 : Rat) - (q11EdgeS000G034082E0LogY ^ 2))))) + ((q11EdgeS000G034082E0LogUp - q11EdgeS000G034082E0LogDown) / q11EdgeS000G034082E0LogDown)) + ((q11EdgeS000G034082E0LogK : Rat) * L2.hi))) = N3.frac (1930093654638) 1099511627776 := root129_rup_cert (1930093654638 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G034082E0LogPositive.lo = N3.frac (965046827211) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G034082E0LogPositive.hi = N3.frac (965046827319) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930093654422 : Int) * 549755813888 = (965046827211 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082E0LogY) * q11EdgeS000G034082E0LogP6) / ((1 : Rat) - (q11EdgeS000G034082E0LogY ^ 2))))) + ((q11EdgeS000G034082E0LogK : Rat) * L2.lo))) = q11EdgeS000G034082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930093654638 : Int) * 549755813888 = (965046827319 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G034082E0LogY * q11EdgeS000G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082E0LogY) * q11EdgeS000G034082E0LogP6) / ((1 : Rat) - (q11EdgeS000G034082E0LogY ^ 2))))) + ((q11EdgeS000G034082E0LogUp - q11EdgeS000G034082E0LogDown) / q11EdgeS000G034082E0LogDown)) + ((q11EdgeS000G034082E0LogK : Rat) * L2.hi))) = q11EdgeS000G034082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G034082E0LogValue : QI := ⟨((965046827211 : Rat) / 549755813888), ((965046827319 : Rat) / 549755813888)⟩
theorem q11EdgeS000G034082E0LogValue_exact : logI q11EdgeS000G034082E0LogArgument = q11EdgeS000G034082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G034082E0LogArgument q11EdgeS000G034082E0LogK q11EdgeS000G034082E0LogPositive q11EdgeS000G034082E0LogValue q11EdgeS000G034082E0LogK_exact q11EdgeS000G034082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082E0LogArgument = N3.frac (9053012775218414961329249190003425284047041) (1564689893027194140345171817223076025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564689893027194140345171817223076025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564689893027194140345171817223076024999999 rfl
  have hInt7 : (0 : Int) * 1564689893027194140345171817223076025000000 < (9053012775218414961329249190003425284047041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9053012775218414961329249190003425284047040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G034082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082E0LogPositive.lo = N3.frac (965046827211) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G034082E0LogPositive.hi = N3.frac (965046827319) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G034082E0LogValue.lo = N3.frac (965046827211) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G034082E0LogValue.hi = N3.frac (965046827319) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (965046827211 : Int) * 549755813888 = (965046827211 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G034082E0LogPositive.lo = q11EdgeS000G034082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (965046827319 : Int) * 549755813888 = (965046827319 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G034082E0LogPositive.hi = q11EdgeS000G034082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G034082E0AtanMagnitude : Rat := ((3007868477294095732321 : Rat) / 75762777925000000000)
def q11EdgeS000G034082E0AtanReduced : Rat := ((75762777925000000000 : Rat) / 3007868477294095732321)
def q11EdgeS000G034082E0AtanRatio : Rat := ((75762777925000000000 : Rat) / 3007868477294095732321)
def q11EdgeS000G034082E0AtanDown : Rat := ((3461839169 : Rat) / 137438953472)
def q11EdgeS000G034082E0AtanUp : Rat := ((27694713353 : Rat) / 1099511627776)
def q11EdgeS000G034082E0AtanIndex : Nat := 0
theorem q11EdgeS000G034082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G034082E0AtanArgument = q11EdgeS000G034082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G034082E0AtanArgument = N3.frac (3007868477294095732321) (75762777925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (0 : Int) * 75762777925000000000 ≤ (3007868477294095732321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007868477294095732321 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G034082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G034082E0AtanMagnitude = N3.frac (3007868477294095732321) (75762777925000000000) := rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007868477294095732321 : Int) * 75762777925000000000 = (3007868477294095732321 : Int) * 75762777925000000000 := rfl
  have hBridge11 : q11EdgeS000G034082E0AtanArgument = q11EdgeS000G034082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G034082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G034082E0AtanMagnitude = q11EdgeS000G034082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G034082E0AtanMagnitude = N3.frac (3007868477294095732321) (75762777925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (1 : Int) * 75762777925000000000 < (3007868477294095732321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2932105699369095732320 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G034082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007868477294095732321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007868477294095732321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 75762777925000000000 * (3007868477294095732321 : Int) = (75762777925000000000 : Int) * 1 * (3007868477294095732321 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G034082E0AtanMagnitude) = N3.frac (75762777925000000000) (3007868477294095732321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G034082E0AtanReduced = N3.frac (75762777925000000000) (3007868477294095732321) := rfl
  have hInt14 : (3007868477294095732321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007868477294095732321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (75762777925000000000 : Int) * 3007868477294095732321 = (75762777925000000000 : Int) * 3007868477294095732321 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G034082E0AtanMagnitude) = q11EdgeS000G034082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G034082E0AtanIndex_exact : atIdx q11EdgeS000G034082E0AtanReduced = q11EdgeS000G034082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G034082E0AtanReduced = N3.frac (75762777925000000000) (3007868477294095732321) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007868477294095732321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007868477294095732320 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (75762777925000000000 : Int) * 8 < (1 : Int) * 3007868477294095732321 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2401766253894095732320 rfl
  have hBridge13 : q11EdgeS000G034082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G034082E0AtanIndex]
theorem q11EdgeS000G034082E0AtanRatio_exact : (q11EdgeS000G034082E0AtanReduced - (q11EdgeS000G034082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G034082E0AtanReduced * ((q11EdgeS000G034082E0AtanIndex : Rat) / 4)) = q11EdgeS000G034082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G034082E0AtanReduced = N3.frac (75762777925000000000) (3007868477294095732321) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G034082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G034082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G034082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G034082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007868477294095732321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007868477294095732321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((75762777925000000000 : Int) * 1 - (0 : Int) * 3007868477294095732321) * (3007868477294095732321 : Int) = (75762777925000000000 : Int) * 3007868477294095732321 * 1 := rfl
  have hBridge16 : (q11EdgeS000G034082E0AtanReduced - ((q11EdgeS000G034082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (75762777925000000000) (3007868477294095732321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007868477294095732321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75762777925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007868477294095732321 * 1 := rfl
  have hBridge22 : (q11EdgeS000G034082E0AtanReduced * ((q11EdgeS000G034082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G034082E0AtanReduced * ((q11EdgeS000G034082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007868477294095732321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007868477294095732321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (75762777925000000000 : Int) * 1 * (3007868477294095732321 : Int) = (75762777925000000000 : Int) * 3007868477294095732321 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082E0AtanReduced - ((q11EdgeS000G034082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082E0AtanReduced * ((q11EdgeS000G034082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (75762777925000000000) (3007868477294095732321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G034082E0AtanRatio = N3.frac (75762777925000000000) (3007868477294095732321) := rfl
  have hInt35 : (3007868477294095732321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007868477294095732321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (75762777925000000000 : Int) * 3007868477294095732321 = (75762777925000000000 : Int) * 3007868477294095732321 := rfl
  have hBridge38 : ((q11EdgeS000G034082E0AtanReduced - ((q11EdgeS000G034082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082E0AtanReduced * ((q11EdgeS000G034082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G034082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G034082E0AtanDown_exact : rdn q11EdgeS000G034082E0AtanRatio = q11EdgeS000G034082E0AtanDown := by
  have hBridge1 : q11EdgeS000G034082E0AtanRatio = N3.frac (75762777925000000000) (3007868477294095732321) := rfl
  have hInt2 : 0 < (3007868477294095732321 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27694713352 : Int) * 3007868477294095732321 ≤ (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1971647736123383350008 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 < ((27694713352 : Int)+1) * 3007868477294095732321 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1036220741170712382312 rfl
  have hBridge5 : (rdn q11EdgeS000G034082E0AtanRatio) = N3.frac (27694713352) 1099511627776 := root129_rdn_cert (27694713352 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082E0AtanDown = N3.frac (3461839169) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27694713352 : Int) * 137438953472 = (3461839169 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G034082E0AtanRatio) = q11EdgeS000G034082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G034082E0AtanUp_exact : rup q11EdgeS000G034082E0AtanRatio = q11EdgeS000G034082E0AtanUp := by
  have hBridge1 : q11EdgeS000G034082E0AtanRatio = N3.frac (75762777925000000000) (3007868477294095732321) := rfl
  have hInt2 : 0 < (3007868477294095732321 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27694713353 : Int)-1) * 3007868477294095732321 < (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971647736123383350007 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 ≤ (27694713353 : Int) * 3007868477294095732321 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1036220741170712382313 rfl
  have hBridge5 : (rup q11EdgeS000G034082E0AtanRatio) = N3.frac (27694713353) 1099511627776 := root129_rup_cert (27694713353 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082E0AtanUp = N3.frac (27694713353) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27694713353 : Int) * 1099511627776 = (27694713353 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G034082E0AtanRatio) = q11EdgeS000G034082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G034082E0AtanH0 : Rat := ((8331243242804799881918087626463164667463832533915346972712565994768216145228705094651527072451681209701255793974597 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G034082E0AtanH1 : Rat := ((146992583356775418847138800713456146461855197908887149173195695992816620720393791030156513083 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G034082E0AtanH2 : Rat := ((4668695108805720181687524186459494493944861307570746993190159629943877 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G034082E0AtanH3 : Rat := ((35306958367487228974574300432961682951518681919 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G034082E0AtanH4 : Rat := ((207676266272376185907575 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G034082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082E0AtanP1 : Rat := ((11984330432022610561 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G034082E0AtanP2 : Rat := ((143624175903903251492554295941468734721 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G034082E0AtanP3 : Rat := ((1721239582059316267636317804869648588247611960728001988481 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G034082E0AtanP4 : Rat := ((20627903904075343367912346853410450658824084858732919618451731847160670947841 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G034082E0AtanP5 : Rat := ((247211616506448154824446544403682434378562124559722181702588475760772301242235050024579086748801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G034082E0AtanP6 : Rat := ((2962665698847729739427789992552286284070323748070798119653411839764757302189074877230953428689342560752290056687361 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G034082E0AtanH6_exact : hsum (-q11EdgeS000G034082E0AtanDown ^ 2) 6 0 = q11EdgeS000G034082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G034082E0AtanDown = N3.frac (3461839169) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3461839169 : Int) * (3461839169 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11984330432022610561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E0AtanDown ^ 2) = (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) := pow_two q11EdgeS000G034082E0AtanDown
  have hBridge8 : (q11EdgeS000G034082E0AtanDown ^ 2) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082E0AtanDown ^ 2)) = N3.frac (-11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G034082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G034082E0AtanH5_exact : hsum (-q11EdgeS000G034082E0AtanDown ^ 2) 5 1 = q11EdgeS000G034082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G034082E0AtanDown = N3.frac (3461839169) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3461839169 : Int) * (3461839169 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11984330432022610561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E0AtanDown ^ 2) = (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) := pow_two q11EdgeS000G034082E0AtanDown
  have hBridge8 : (q11EdgeS000G034082E0AtanDown ^ 2) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082E0AtanDown ^ 2)) = N3.frac (-11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11984330432022610561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH6)) = q11EdgeS000G034082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082E0AtanDown ^ 2) 5 0 q11EdgeS000G034082E0AtanH6 q11EdgeS000G034082E0AtanH5 q11EdgeS000G034082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6e8635aae685dfed : q11EdgeS000G034082E0AtanH4 = N3.frac (207676266272376185907575) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G034082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E0AtanH4_exact : hsum (-q11EdgeS000G034082E0AtanDown ^ 2) 4 2 = q11EdgeS000G034082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G034082E0AtanDown = N3.frac (3461839169) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3461839169 : Int) * (3461839169 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11984330432022610561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E0AtanDown ^ 2) = (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) := pow_two q11EdgeS000G034082E0AtanDown
  have hBridge8 : (q11EdgeS000G034082E0AtanDown ^ 2) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082E0AtanDown ^ 2)) = N3.frac (-11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082E0AtanH4 = N3.frac (207676266272376185907575) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6e8635aae685dfed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11984330432022610561 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-11984330432022610561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH5) = N3.frac (-11984330432022610561) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-11984330432022610561 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207676266272376185907575 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH5)) = N3.frac (207676266272376185907575) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207676266272376185907575 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207676266272376185907575 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH5)) = q11EdgeS000G034082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082E0AtanDown ^ 2) 4 1 q11EdgeS000G034082E0AtanH5 q11EdgeS000G034082E0AtanH4 q11EdgeS000G034082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2814d9367b41a2ce : q11EdgeS000G034082E0AtanH3 = N3.frac (35306958367487228974574300432961682951518681919) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G034082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E0AtanH3_exact : hsum (-q11EdgeS000G034082E0AtanDown ^ 2) 3 3 = q11EdgeS000G034082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G034082E0AtanDown = N3.frac (3461839169) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3461839169 : Int) * (3461839169 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11984330432022610561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E0AtanDown ^ 2) = (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) := pow_two q11EdgeS000G034082E0AtanDown
  have hBridge8 : (q11EdgeS000G034082E0AtanDown ^ 2) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082E0AtanDown ^ 2)) = N3.frac (-11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082E0AtanH3 = N3.frac (35306958367487228974574300432961682951518681919) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2814d9367b41a2ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082E0AtanH4 = N3.frac (207676266272376185907575) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6e8635aae685dfed
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11984330432022610561 : Int) * (207676266272376185907575 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-2488860997896868802611044416188810564899575 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH4) = N3.frac (-2488860997896868802611044416188810564899575) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-2488860997896868802611044416188810564899575 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35306958367487228974574300432961682951518681919 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH4)) = N3.frac (35306958367487228974574300432961682951518681919) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35306958367487228974574300432961682951518681919 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35306958367487228974574300432961682951518681919 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH4)) = q11EdgeS000G034082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082E0AtanDown ^ 2) 3 2 q11EdgeS000G034082E0AtanH4 q11EdgeS000G034082E0AtanH3 q11EdgeS000G034082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c70f3cd449b8d90a : q11EdgeS000G034082E0AtanH2 = N3.frac (4668695108805720181687524186459494493944861307570746993190159629943877) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G034082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E0AtanH2_exact : hsum (-q11EdgeS000G034082E0AtanDown ^ 2) 2 4 = q11EdgeS000G034082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G034082E0AtanDown = N3.frac (3461839169) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3461839169 : Int) * (3461839169 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11984330432022610561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E0AtanDown ^ 2) = (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) := pow_two q11EdgeS000G034082E0AtanDown
  have hBridge8 : (q11EdgeS000G034082E0AtanDown ^ 2) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082E0AtanDown ^ 2)) = N3.frac (-11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082E0AtanH2 = N3.frac (4668695108805720181687524186459494493944861307570746993190159629943877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c70f3cd449b8d90a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082E0AtanH3 = N3.frac (35306958367487228974574300432961682951518681919) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2814d9367b41a2ce
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11984330432022610561 : Int) * (35306958367487228974574300432961682951518681919 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-423130255625632547707235473331304052554792726881437832208169146559 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH3) = N3.frac (-423130255625632547707235473331304052554792726881437832208169146559) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-423130255625632547707235473331304052554792726881437832208169146559 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4668695108805720181687524186459494493944861307570746993190159629943877 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH3)) = N3.frac (4668695108805720181687524186459494493944861307570746993190159629943877) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4668695108805720181687524186459494493944861307570746993190159629943877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4668695108805720181687524186459494493944861307570746993190159629943877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH3)) = q11EdgeS000G034082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082E0AtanDown ^ 2) 2 3 q11EdgeS000G034082E0AtanH3 q11EdgeS000G034082E0AtanH2 q11EdgeS000G034082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2b0ed6c8253f595f : q11EdgeS000G034082E0AtanH1 = N3.frac (146992583356775418847138800713456146461855197908887149173195695992816620720393791030156513083) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G034082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E0AtanH1_exact : hsum (-q11EdgeS000G034082E0AtanDown ^ 2) 1 5 = q11EdgeS000G034082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G034082E0AtanDown = N3.frac (3461839169) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3461839169 : Int) * (3461839169 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11984330432022610561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E0AtanDown ^ 2) = (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) := pow_two q11EdgeS000G034082E0AtanDown
  have hBridge8 : (q11EdgeS000G034082E0AtanDown ^ 2) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082E0AtanDown ^ 2)) = N3.frac (-11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082E0AtanH1 = N3.frac (146992583356775418847138800713456146461855197908887149173195695992816620720393791030156513083) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2b0ed6c8253f595f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082E0AtanH2 = N3.frac (4668695108805720181687524186459494493944861307570746993190159629943877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c70f3cd449b8d90a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11984330432022610561 : Int) * (4668695108805720181687524186459494493944861307570746993190159629943877 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-55951184870295505364622418595839539047676758872623919600692694952779356272077447457484997 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH2) = N3.frac (-55951184870295505364622418595839539047676758872623919600692694952779356272077447457484997) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-55951184870295505364622418595839539047676758872623919600692694952779356272077447457484997 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146992583356775418847138800713456146461855197908887149173195695992816620720393791030156513083 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH2)) = N3.frac (146992583356775418847138800713456146461855197908887149173195695992816620720393791030156513083) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146992583356775418847138800713456146461855197908887149173195695992816620720393791030156513083 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146992583356775418847138800713456146461855197908887149173195695992816620720393791030156513083 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH2)) = q11EdgeS000G034082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082E0AtanDown ^ 2) 1 4 q11EdgeS000G034082E0AtanH2 q11EdgeS000G034082E0AtanH1 q11EdgeS000G034082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2e69a57a5a80af05 : q11EdgeS000G034082E0AtanH0 = N3.frac (8331243242804799881918087626463164667463832533915346972712565994768216145228705094651527072451681209701255793974597) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G034082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E0AtanH0_exact : hsum (-q11EdgeS000G034082E0AtanDown ^ 2) 0 6 = q11EdgeS000G034082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G034082E0AtanDown = N3.frac (3461839169) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3461839169 : Int) * (3461839169 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11984330432022610561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082E0AtanDown ^ 2) = (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) := pow_two q11EdgeS000G034082E0AtanDown
  have hBridge8 : (q11EdgeS000G034082E0AtanDown ^ 2) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082E0AtanDown ^ 2)) = N3.frac (-11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082E0AtanH0 = N3.frac (8331243242804799881918087626463164667463832533915346972712565994768216145228705094651527072451681209701255793974597) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2e69a57a5a80af05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082E0AtanH1 = N3.frac (146992583356775418847138800713456146461855197908887149173195695992816620720393791030156513083) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2b0ed6c8253f595f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11984330432022610561 : Int) * (146992583356775418847138800713456146461855197908887149173195695992816620720393791030156513083 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-1761607690004223950251847840889399589469258819197259736215538783506629321944000108631165657219711648534610469563 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH1) = N3.frac (-1761607690004223950251847840889399589469258819197259736215538783506629321944000108631165657219711648534610469563) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-1761607690004223950251847840889399589469258819197259736215538783506629321944000108631165657219711648534610469563 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8331243242804799881918087626463164667463832533915346972712565994768216145228705094651527072451681209701255793974597 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH1)) = N3.frac (8331243242804799881918087626463164667463832533915346972712565994768216145228705094651527072451681209701255793974597) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8331243242804799881918087626463164667463832533915346972712565994768216145228705094651527072451681209701255793974597 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8331243242804799881918087626463164667463832533915346972712565994768216145228705094651527072451681209701255793974597 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082E0AtanDown ^ 2)) * q11EdgeS000G034082E0AtanH1)) = q11EdgeS000G034082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082E0AtanDown ^ 2) 0 5 q11EdgeS000G034082E0AtanH1 q11EdgeS000G034082E0AtanH0 q11EdgeS000G034082E0AtanH1_exact hBridge33
theorem q11EdgeS000G034082E0AtanP0_exact : (q11EdgeS000G034082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G034082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G034082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cd4df6646cb29be9 : q11EdgeS000G034082E0AtanP1 = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G034082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E0AtanP1_exact : (q11EdgeS000G034082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G034082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G034082E0AtanP1 = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_cd4df6646cb29be9
  have hBridge2 : q11EdgeS000G034082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082E0AtanDown = N3.frac (3461839169) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3461839169 : Int) * (3461839169 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11984330432022610561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E0AtanDown ^ 2) = (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) := pow_two q11EdgeS000G034082E0AtanDown
  have hBridge10 : (q11EdgeS000G034082E0AtanDown ^ 2) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11984330432022610561 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11984330432022610561 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082E0AtanP0 * (q11EdgeS000G034082E0AtanDown ^ 2)) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11984330432022610561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (11984330432022610561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082E0AtanP0 * (q11EdgeS000G034082E0AtanDown ^ 2)) = q11EdgeS000G034082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E0AtanDown ^ 2) 0 q11EdgeS000G034082E0AtanP0 q11EdgeS000G034082E0AtanP1 q11EdgeS000G034082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_286e962486fef59f : q11EdgeS000G034082E0AtanP2 = N3.frac (143624175903903251492554295941468734721) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G034082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E0AtanP2_exact : (q11EdgeS000G034082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G034082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G034082E0AtanP2 = N3.frac (143624175903903251492554295941468734721) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_286e962486fef59f
  have hBridge2 : q11EdgeS000G034082E0AtanP1 = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_cd4df6646cb29be9
  have hBridge3 : q11EdgeS000G034082E0AtanDown = N3.frac (3461839169) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3461839169 : Int) * (3461839169 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11984330432022610561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E0AtanDown ^ 2) = (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) := pow_two q11EdgeS000G034082E0AtanDown
  have hBridge10 : (q11EdgeS000G034082E0AtanDown ^ 2) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11984330432022610561 : Int) * (11984330432022610561 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (143624175903903251492554295941468734721 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082E0AtanP1 * (q11EdgeS000G034082E0AtanDown ^ 2)) = N3.frac (143624175903903251492554295941468734721) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143624175903903251492554295941468734721 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (143624175903903251492554295941468734721 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082E0AtanP1 * (q11EdgeS000G034082E0AtanDown ^ 2)) = q11EdgeS000G034082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E0AtanDown ^ 2) 1 q11EdgeS000G034082E0AtanP1 q11EdgeS000G034082E0AtanP2 q11EdgeS000G034082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7d460b96946f2729 : q11EdgeS000G034082E0AtanP3 = N3.frac (1721239582059316267636317804869648588247611960728001988481) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G034082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E0AtanP3_exact : (q11EdgeS000G034082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G034082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G034082E0AtanP3 = N3.frac (1721239582059316267636317804869648588247611960728001988481) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7d460b96946f2729
  have hBridge2 : q11EdgeS000G034082E0AtanP2 = N3.frac (143624175903903251492554295941468734721) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_286e962486fef59f
  have hBridge3 : q11EdgeS000G034082E0AtanDown = N3.frac (3461839169) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3461839169 : Int) * (3461839169 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11984330432022610561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E0AtanDown ^ 2) = (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) := pow_two q11EdgeS000G034082E0AtanDown
  have hBridge10 : (q11EdgeS000G034082E0AtanDown ^ 2) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (143624175903903251492554295941468734721 : Int) * (11984330432022610561 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1721239582059316267636317804869648588247611960728001988481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082E0AtanP2 * (q11EdgeS000G034082E0AtanDown ^ 2)) = N3.frac (1721239582059316267636317804869648588247611960728001988481) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1721239582059316267636317804869648588247611960728001988481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1721239582059316267636317804869648588247611960728001988481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082E0AtanP2 * (q11EdgeS000G034082E0AtanDown ^ 2)) = q11EdgeS000G034082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E0AtanDown ^ 2) 2 q11EdgeS000G034082E0AtanP2 q11EdgeS000G034082E0AtanP3 q11EdgeS000G034082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_41fd6e05da405767 : q11EdgeS000G034082E0AtanP4 = N3.frac (20627903904075343367912346853410450658824084858732919618451731847160670947841) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G034082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E0AtanP4_exact : (q11EdgeS000G034082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G034082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G034082E0AtanP4 = N3.frac (20627903904075343367912346853410450658824084858732919618451731847160670947841) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_41fd6e05da405767
  have hBridge2 : q11EdgeS000G034082E0AtanP3 = N3.frac (1721239582059316267636317804869648588247611960728001988481) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7d460b96946f2729
  have hBridge3 : q11EdgeS000G034082E0AtanDown = N3.frac (3461839169) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3461839169 : Int) * (3461839169 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11984330432022610561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E0AtanDown ^ 2) = (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) := pow_two q11EdgeS000G034082E0AtanDown
  have hBridge10 : (q11EdgeS000G034082E0AtanDown ^ 2) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1721239582059316267636317804869648588247611960728001988481 : Int) * (11984330432022610561 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (20627903904075343367912346853410450658824084858732919618451731847160670947841 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082E0AtanP3 * (q11EdgeS000G034082E0AtanDown ^ 2)) = N3.frac (20627903904075343367912346853410450658824084858732919618451731847160670947841) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20627903904075343367912346853410450658824084858732919618451731847160670947841 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (20627903904075343367912346853410450658824084858732919618451731847160670947841 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082E0AtanP3 * (q11EdgeS000G034082E0AtanDown ^ 2)) = q11EdgeS000G034082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E0AtanDown ^ 2) 3 q11EdgeS000G034082E0AtanP3 q11EdgeS000G034082E0AtanP4 q11EdgeS000G034082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a8218f2016edd7eb : q11EdgeS000G034082E0AtanP5 = N3.frac (247211616506448154824446544403682434378562124559722181702588475760772301242235050024579086748801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G034082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E0AtanP5_exact : (q11EdgeS000G034082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G034082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G034082E0AtanP5 = N3.frac (247211616506448154824446544403682434378562124559722181702588475760772301242235050024579086748801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a8218f2016edd7eb
  have hBridge2 : q11EdgeS000G034082E0AtanP4 = N3.frac (20627903904075343367912346853410450658824084858732919618451731847160670947841) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_41fd6e05da405767
  have hBridge3 : q11EdgeS000G034082E0AtanDown = N3.frac (3461839169) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3461839169 : Int) * (3461839169 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11984330432022610561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E0AtanDown ^ 2) = (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) := pow_two q11EdgeS000G034082E0AtanDown
  have hBridge10 : (q11EdgeS000G034082E0AtanDown ^ 2) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20627903904075343367912346853410450658824084858732919618451731847160670947841 : Int) * (11984330432022610561 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (247211616506448154824446544403682434378562124559722181702588475760772301242235050024579086748801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082E0AtanP4 * (q11EdgeS000G034082E0AtanDown ^ 2)) = N3.frac (247211616506448154824446544403682434378562124559722181702588475760772301242235050024579086748801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (247211616506448154824446544403682434378562124559722181702588475760772301242235050024579086748801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (247211616506448154824446544403682434378562124559722181702588475760772301242235050024579086748801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082E0AtanP4 * (q11EdgeS000G034082E0AtanDown ^ 2)) = q11EdgeS000G034082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E0AtanDown ^ 2) 4 q11EdgeS000G034082E0AtanP4 q11EdgeS000G034082E0AtanP5 q11EdgeS000G034082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3bc3315ebc1a0fd4 : q11EdgeS000G034082E0AtanP6 = N3.frac (2962665698847729739427789992552286284070323748070798119653411839764757302189074877230953428689342560752290056687361) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G034082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E0AtanP6_exact : (q11EdgeS000G034082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G034082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G034082E0AtanP6 = N3.frac (2962665698847729739427789992552286284070323748070798119653411839764757302189074877230953428689342560752290056687361) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3bc3315ebc1a0fd4
  have hBridge2 : q11EdgeS000G034082E0AtanP5 = N3.frac (247211616506448154824446544403682434378562124559722181702588475760772301242235050024579086748801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a8218f2016edd7eb
  have hBridge3 : q11EdgeS000G034082E0AtanDown = N3.frac (3461839169) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3461839169 : Int) * (3461839169 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11984330432022610561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082E0AtanDown ^ 2) = (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanDown) := pow_two q11EdgeS000G034082E0AtanDown
  have hBridge10 : (q11EdgeS000G034082E0AtanDown ^ 2) = N3.frac (11984330432022610561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (247211616506448154824446544403682434378562124559722181702588475760772301242235050024579086748801 : Int) * (11984330432022610561 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (2962665698847729739427789992552286284070323748070798119653411839764757302189074877230953428689342560752290056687361 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082E0AtanP5 * (q11EdgeS000G034082E0AtanDown ^ 2)) = N3.frac (2962665698847729739427789992552286284070323748070798119653411839764757302189074877230953428689342560752290056687361) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2962665698847729739427789992552286284070323748070798119653411839764757302189074877230953428689342560752290056687361 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (2962665698847729739427789992552286284070323748070798119653411839764757302189074877230953428689342560752290056687361 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082E0AtanP5 * (q11EdgeS000G034082E0AtanDown ^ 2)) = q11EdgeS000G034082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082E0AtanDown ^ 2) 5 q11EdgeS000G034082E0AtanP5 q11EdgeS000G034082E0AtanP6 q11EdgeS000G034082E0AtanP5_exact hBridge19
def q11EdgeS000G034082E0AtanSeries : QI := ⟨((7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271 : Rat) / (45045 * 2 ^ 481)), ((7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G034082E0AtanShifted : QI := ⟨((7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271 : Rat) / (45045 * 2 ^ 481)), ((7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G034082E0AtanPositive : QI := ⟨((8290972567575591866656901161532953655148931006410773444056805169648945589020302295120222065545468734596782440229548006834818835217678407493007825839161484088794139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8290972567580470573965221246530536018912929253406191533070803619912401575765449137376448556032556182855150908940595726329527268430753551674015354007930088522163173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G034082E0AtanValue : QI := ⟨((1699419967523 : Rat) / 1099511627776), ((1699419967525 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_aae1d0a2f0d528e5 : q11EdgeS000G034082E0AtanSeries.lo = N3.frac (7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G034082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58f337e14f23f749 : q11EdgeS000G034082E0AtanSeries.hi = N3.frac (7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G034082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E0AtanSeries_exact : atser q11EdgeS000G034082E0AtanRatio = q11EdgeS000G034082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G034082E0AtanRatio q11EdgeS000G034082E0AtanDown q11EdgeS000G034082E0AtanUp q11EdgeS000G034082E0AtanH0 q11EdgeS000G034082E0AtanP6 q11EdgeS000G034082E0AtanSeries
    q11EdgeS000G034082E0AtanDown_exact q11EdgeS000G034082E0AtanUp_exact q11EdgeS000G034082E0AtanH0_exact q11EdgeS000G034082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082E0AtanDown = N3.frac (3461839169) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G034082E0AtanUp = N3.frac (27694713353) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082E0AtanH0 = N3.frac (8331243242804799881918087626463164667463832533915346972712565994768216145228705094651527072451681209701255793974597) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2e69a57a5a80af05
  have hBridge7 : q11EdgeS000G034082E0AtanP6 = N3.frac (2962665698847729739427789992552286284070323748070798119653411839764757302189074877230953428689342560752290056687361) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3bc3315ebc1a0fd4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (3461839169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3461839169 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G034082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3461839169 : Int) * (8331243242804799881918087626463164667463832533915346972712565994768216145228705094651527072451681209701255793974597 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (28841424184408233652430610594864424381523155356764669080361935139186059727810923759814508825077130871645110096069454085589893 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanH0) = N3.frac (28841424184408233652430610594864424381523155356764669080361935139186059727810923759814508825077130871645110096069454085589893) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3461839169 : Int) * (2962665698847729739427789992552286284070323748070798119653411839764757302189074877230953428689342560752290056687361 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (10256272160923828978677287043323722938696107501582377115707729811385988574496908853871980838651614409671039824689536697043009 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanP6) = N3.frac (10256272160923828978677287043323722938696107501582377115707729811385988574496908853871980838651614409671039824689536697043009) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10256272160923828978677287043323722938696107501582377115707729811385988574496908853871980838651614409671039824689536697043009 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (10256272160923828978677287043323722938696107501582377115707729811385988574496908853871980838651614409671039824689536697043009 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanP6) / (13 : Rat)) = N3.frac (10256272160923828978677287043323722938696107501582377115707729811385988574496908853871980838651614409671039824689536697043009) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((28841424184408233652430610594864424381523155356764669080361935139186059727810923759814508825077130871645110096069454085589893 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (10256272160923828978677287043323722938696107501582377115707729811385988574496908853871980838651614409671039824689536697043009 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanH0) - ((q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanP6) / (13 : Rat))) = N3.frac (7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((28841424184408233652430610594864424381523155356764669080361935139186059727810923759814508825077130871645110096069454085589893 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (10256272160923828978677287043323722938696107501582377115707729811385988574496908853871980838651614409671039824689536697043009 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (7082388294107122677402428559875092378064897274829378739641278816452248205979034188436146331222305591448135570432420986518176897225089300809798301641 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanH0) + ((q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanP6) / (13 : Rat))) = N3.frac (7082388294107122677402428559875092378064897274829378739641278816452248205979034188436146331222305591448135570432420986518176897225089300809798301641) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27694713353 : Int) * 137438953472 - (3461839169 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G034082E0AtanUp - q11EdgeS000G034082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7082388294107122677402428559875092378064897274829378739641278816452248205979034188436146331222305591448135570432420986518176897225089300809798301641 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanH0) + ((q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G034082E0AtanUp - q11EdgeS000G034082E0AtanDown)) = N3.frac (7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G034082E0AtanSeries.lo = N3.frac (7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aae1d0a2f0d528e5
  have hBridge52 : q11EdgeS000G034082E0AtanSeries.hi = N3.frac (7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_58f337e14f23f749
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanH0) - ((q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanP6) / (13 : Rat))) = q11EdgeS000G034082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanH0) + ((q11EdgeS000G034082E0AtanDown * q11EdgeS000G034082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G034082E0AtanUp - q11EdgeS000G034082E0AtanDown)) = q11EdgeS000G034082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6f57e1750013b50c : q11EdgeS000G034082E0AtanShifted.lo = N3.frac (7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G034082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a2bfa1122182c23 : q11EdgeS000G034082E0AtanShifted.hi = N3.frac (7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G034082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E0AtanShifted_exact : atanS q11EdgeS000G034082E0AtanReduced = q11EdgeS000G034082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G034082E0AtanReduced q11EdgeS000G034082E0AtanRatio q11EdgeS000G034082E0AtanIndex q11EdgeS000G034082E0AtanSeries q11EdgeS000G034082E0AtanShifted
    q11EdgeS000G034082E0AtanIndex_exact q11EdgeS000G034082E0AtanRatio_exact q11EdgeS000G034082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082E0AtanSeries.lo = N3.frac (7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aae1d0a2f0d528e5
  have hBridge5 : q11EdgeS000G034082E0AtanSeries.hi = N3.frac (7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_58f337e14f23f749
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G034082E0AtanSeries.lo) = N3.frac (7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G034082E0AtanSeries.hi) = N3.frac (7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G034082E0AtanShifted.lo = N3.frac (7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6f57e1750013b50c
  have hBridge17 : q11EdgeS000G034082E0AtanShifted.hi = N3.frac (7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8a2bfa1122182c23
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G034082E0AtanSeries.lo) = q11EdgeS000G034082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G034082E0AtanSeries.hi) = q11EdgeS000G034082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G034082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c2c1eddff2de551c : q11EdgeS000G034082E0AtanPositive.lo = N3.frac (8290972567575591866656901161532953655148931006410773444056805169648945589020302295120222065545468734596782440229548006834818835217678407493007825839161484088794139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G034082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6584c14f89ed0cce : q11EdgeS000G034082E0AtanPositive.hi = N3.frac (8290972567580470573965221246530536018912929253406191533070803619912401575765449137376448556032556182855150908940595726329527268430753551674015354007930088522163173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G034082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082E0AtanPositive_exact : atanP q11EdgeS000G034082E0AtanMagnitude = q11EdgeS000G034082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G034082E0AtanMagnitude q11EdgeS000G034082E0AtanReduced q11EdgeS000G034082E0AtanShifted q11EdgeS000G034082E0AtanPositive
    q11EdgeS000G034082E0AtanReduced_exact q11EdgeS000G034082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082E0AtanMagnitude = N3.frac (3007868477294095732321) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (1 : Int) * 75762777925000000000 < (3007868477294095732321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2932105699369095732320 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G034082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G034082E0AtanShifted.lo = N3.frac (7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6f57e1750013b50c
  have hBridge24 : q11EdgeS000G034082E0AtanShifted.hi = N3.frac (7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8a2bfa1122182c23
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (7082388294362907445651613031631297775926734495532189482548780707275527315526627131663240155099088996755959631453394016094382053358027317453243201481 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8290972567575591866656901161532953655148931006410773444056805169648945589020302295120222065545468734596782440229548006834818835217678407493007825839161484088794139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082E0AtanShifted.hi) = N3.frac (8290972567575591866656901161532953655148931006410773444056805169648945589020302295120222065545468734596782440229548006834818835217678407493007825839161484088794139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (7082388294107122677331352593799890243242663675619145339676114791466282332567179620843241430401042013090802743220565298659156591239990811499290249271 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8290972567580470573965221246530536018912929253406191533070803619912401575765449137376448556032556182855150908940595726329527268430753551674015354007930088522163173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082E0AtanShifted.lo) = N3.frac (8290972567580470573965221246530536018912929253406191533070803619912401575765449137376448556032556182855150908940595726329527268430753551674015354007930088522163173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G034082E0AtanPositive.lo = N3.frac (8290972567575591866656901161532953655148931006410773444056805169648945589020302295120222065545468734596782440229548006834818835217678407493007825839161484088794139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c2c1eddff2de551c
  have hBridge46 : q11EdgeS000G034082E0AtanPositive.hi = N3.frac (8290972567580470573965221246530536018912929253406191533070803619912401575765449137376448556032556182855150908940595726329527268430753551674015354007930088522163173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6584c14f89ed0cce
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8290972567575591866656901161532953655148931006410773444056805169648945589020302295120222065545468734596782440229548006834818835217678407493007825839161484088794139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8290972567575591866656901161532953655148931006410773444056805169648945589020302295120222065545468734596782440229548006834818835217678407493007825839161484088794139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082E0AtanShifted.hi) = q11EdgeS000G034082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8290972567580470573965221246530536018912929253406191533070803619912401575765449137376448556032556182855150908940595726329527268430753551674015354007930088522163173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8290972567580470573965221246530536018912929253406191533070803619912401575765449137376448556032556182855150908940595726329527268430753551674015354007930088522163173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082E0AtanShifted.lo) = q11EdgeS000G034082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G034082E0AtanValue_exact : atanI q11EdgeS000G034082E0AtanArgument = q11EdgeS000G034082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G034082E0AtanArgument q11EdgeS000G034082E0AtanMagnitude q11EdgeS000G034082E0AtanPositive q11EdgeS000G034082E0AtanValue
    q11EdgeS000G034082E0AtanMagnitude_exact q11EdgeS000G034082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082E0AtanArgument = N3.frac (3007868477294095732321) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (0 : Int) * 75762777925000000000 ≤ (3007868477294095732321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007868477294095732321 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G034082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082E0AtanPositive.lo = N3.frac (8290972567575591866656901161532953655148931006410773444056805169648945589020302295120222065545468734596782440229548006834818835217678407493007825839161484088794139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c2c1eddff2de551c
  have hBridge10 : q11EdgeS000G034082E0AtanPositive.hi = N3.frac (8290972567580470573965221246530536018912929253406191533070803619912401575765449137376448556032556182855150908940595726329527268430753551674015354007930088522163173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6584c14f89ed0cce
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1699419967523 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8290972567575591866656901161532953655148931006410773444056805169648945589020302295120222065545468734596782440229548006834818835217678407493007825839161484088794139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 719226978468829818359060922273674859230743648813423124906158396140086455687512432251384476856390588912667851357853276229522405369903290350137393967892858404864 rfl
  have hInt13 : (8290972567575591866656901161532953655148931006410773444056805169648945589020302295120222065545468734596782440229548006834818835217678407493007825839161484088794139 : Int) * 1099511627776 < ((1699419967523 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5363476156054668303306337564445202835854178807450720630313308153063396274290175156876189335604282061593643641366620102668802752392967682602206662606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G034082E0AtanPositive.lo) = N3.frac (1699419967523) 1099511627776 := root129_rdn_cert (1699419967523 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1699419967525 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8290972567580470573965221246530536018912929253406191533070803619912401575765449137376448556032556182855150908940595726329527268430753551674015354007930088522163173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 719257959015860420124242338268024088465458005978269200559880425288322999713869913110008212609184882959014672897517954030872672513997950734043411404597911093247 rfl
  have hInt17 : (8290972567580470573965221246530536018912929253406191533070803619912401575765449137376448556032556182855150908940595726329527268430753551674015354007930088522163173 : Int) * 1099511627776 ≤ (1699419967525 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5363476125074121272704572383029208486624944093093555784237654431034248037746148799395330711868529267299597294545080437991001402125823587941822756588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G034082E0AtanPositive.hi) = N3.frac (1699419967525) 1099511627776 := root129_rup_cert (1699419967525 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G034082E0AtanValue.lo = N3.frac (1699419967523) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G034082E0AtanValue.hi = N3.frac (1699419967525) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699419967523 : Int) * 1099511627776 = (1699419967523 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G034082E0AtanPositive.lo) = q11EdgeS000G034082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699419967525 : Int) * 1099511627776 = (1699419967525 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G034082E0AtanPositive.hi) = q11EdgeS000G034082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G034082E0 : EV := ⟨⟨((-220405327431 : Rat) / 1099511627776), ((-110202663585 : Rat) / 549755813888)⟩, ⟨((965046827211 : Rat) / 1099511627776), ((965046827319 : Rat) / 1099511627776)⟩, ⟨((1699419967523 : Rat) / 1099511627776), ((1699419967525 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G034082E0AtU_exact : edge q11EdgeS000G034082E0U q11EdgeS000G034082Y = q11EdgeS000G034082E0 := by
  refine q11Edge082_exact q11EdgeS000G034082E0U q11EdgeS000G034082Y q11EdgeS000G034082E0LogArgument q11EdgeS000G034082E0AtanArgument q11EdgeS000G034082E0LogValue q11EdgeS000G034082E0AtanValue q11EdgeS000G034082E0
    q11EdgeS000G034082E0LogArgument_exact q11EdgeS000G034082E0AtanArgument_exact q11EdgeS000G034082E0LogValue_exact q11EdgeS000G034082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082E0U = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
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
  have hInt18 : (0 : Int) * 1250875650505354645000 ≤ (3007868477294095732321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007868477294095732321 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G034082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250175130101070929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250175130101070928 rfl
  have hInt22 : (0 : Int) * 250175130101070929 ≤ (15152555585000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15152555585000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G034082E0LogValue.lo = N3.frac (965046827211) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G034082E0LogValue.hi = N3.frac (965046827319) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (965046827211 : Int) * (1099511627776 : Int) = (965046827211 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E0LogValue.lo) = N3.frac (965046827211) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (965046827319 : Int) * (1099511627776 : Int) = (965046827319 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E0LogValue.hi) = N3.frac (965046827319) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G034082E0AtanValue.lo = N3.frac (1699419967523) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G034082E0AtanValue.hi = N3.frac (1699419967525) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((965046827211 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134464800565 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E0LogValue.lo) - (1 : Rat)) = N3.frac (-134464800565) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (275070464526501072545622523904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007868477294095732321 : Int) * (-134464800565 : Int) * (275070464526501072545622523904000 : Int) = (-80890486985020162699712177912273 : Int) * 1250875650505354645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E0LogValue.lo) - (1 : Rat))) = N3.frac (-80890486985020162699712177912273) (275070464526501072545622523904000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15152555585000000 : Int) * (1699419967523 : Int) * (4297976008226579258525351936 : Int) = (402352430002361754155546875 : Int) * 250175130101070929 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G034082Y * q11EdgeS000G034082E0AtanValue.lo) = N3.frac (402352430002361754155546875) (4297976008226579258525351936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (275070464526501072545622523904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (275070464526501072545622523904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-80890486985020162699712177912273 : Int) * 4297976008226579258525351936 + (402352430002361754155546875 : Int) * 275070464526501072545622523904000) * (275070464526501072545622523904000 : Int) = (-55139931464869010433757177912273 : Int) * 275070464526501072545622523904000 * 4297976008226579258525351936 := rfl
  have hBridge57 : ((q11EdgeS000G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082E0AtanValue.lo)) = N3.frac (-55139931464869010433757177912273) (275070464526501072545622523904000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((965046827319 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134464800457 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E0LogValue.hi) - (1 : Rat)) = N3.frac (-134464800457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375352322632505362728112619520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007868477294095732321 : Int) * (-134464800457 : Int) * (1375352322632505362728112619520000 : Int) = (-404452434600251017950798550470697 : Int) * 1250875650505354645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E0LogValue.hi) - (1 : Rat))) = N3.frac (-404452434600251017950798550470697) (1375352322632505362728112619520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15152555585000000 : Int) * (1699419967525 : Int) * (4297976008226579258525351936 : Int) = (402352430002835271517578125 : Int) * 250175130101070929 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G034082Y * q11EdgeS000G034082E0AtanValue.hi) = N3.frac (402352430002835271517578125) (4297976008226579258525351936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375352322632505362728112619520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375352322632505362728112619520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-404452434600251017950798550470697 : Int) * 4297976008226579258525351936 + (402352430002835271517578125 : Int) * 1375352322632505362728112619520000) * (1375352322632505362728112619520000 : Int) = (-275699656999343731065173550470697 : Int) * 1375352322632505362728112619520000 * 4297976008226579258525351936 := rfl
  have hBridge77 : ((q11EdgeS000G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082E0AtanValue.hi)) = N3.frac (-275699656999343731065173550470697) (1375352322632505362728112619520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (275070464526501072545622523904000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-220405327431 : Int) * 275070464526501072545622523904000 ≤ (-55139931464869010433757177912273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165533450551934560942424852529152 rfl
  have hInt80 : (-55139931464869010433757177912273 : Int) * 1099511627776 < ((-220405327431 : Int)+1) * 275070464526501072545622523904000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109537013974566511603197671374847 rfl
  have hBridge81 : (rdn ((q11EdgeS000G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082E0AtanValue.lo))) = N3.frac (-220405327431) 1099511627776 := root129_rdn_cert (-220405327431 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375352322632505362728112619520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-220405327170 : Int)-1) * 1375352322632505362728112619520000 < (-275699656999343731065173550470697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578794964291542202662091518640127 rfl
  have hInt84 : (-275699656999343731065173550470697 : Int) * 1099511627776 ≤ (-220405327170 : Int) * 1375352322632505362728112619520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 796557358340963160066021100879872 rfl
  have hBridge85 : (rup ((q11EdgeS000G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082E0AtanValue.hi))) = N3.frac (-220405327170) 1099511627776 := root129_rup_cert (-220405327170 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G034082E0.g.lo = N3.frac (-220405327431) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-220405327431 : Int) * 1099511627776 = (-220405327431 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082E0AtanValue.lo))) = q11EdgeS000G034082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G034082E0.g.hi = N3.frac (-110202663585) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-220405327170 : Int) * 549755813888 = (-110202663585 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082E0AtanValue.hi))) = q11EdgeS000G034082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G034082E0.l.lo = N3.frac (965046827211) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (965046827211 : Int) * 1099511627776 = (965046827211 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E0LogValue.lo) = q11EdgeS000G034082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G034082E0.l.hi = N3.frac (965046827319) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (965046827319 : Int) * 1099511627776 = (965046827319 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082E0LogValue.hi) = q11EdgeS000G034082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G034082E0.a.lo = N3.frac (1699419967523) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1699419967523 : Int) * 1099511627776 = (1699419967523 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G034082E0AtanValue.lo = q11EdgeS000G034082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G034082E0.a.hi = N3.frac (1699419967525) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1699419967525 : Int) * 1099511627776 = (1699419967525 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G034082E0AtanValue.hi = q11EdgeS000G034082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G034082E0_exact : edge (q11EdgeS000G034082X) q11EdgeS000G034082Y = q11EdgeS000G034082E0 := by
  rw [q11EdgeS000G034082E0U_exact]
  exact q11EdgeS000G034082E0AtU_exact

end Li2Lean.P0.Q11Data
end
