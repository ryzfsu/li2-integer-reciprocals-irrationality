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
def q11EdgeS000G034082F04U : Rat := ((8636808904568191634821 : Rat) / 1250875650505354645000)
def q11EdgeS000G034082F04LogArgument : Rat := ((74600208052547319225229125226248560619702041 : Rat) / 1564689893027194140345171817223076025000000)
def q11EdgeS000G034082F04AtanArgument : Rat := ((8636808904568191634821 : Rat) / 75762777925000000000)
theorem q11EdgeS000G034082F04U_exact : q11EdgeS000G034082X + frequencyEdge 4 = q11EdgeS000G034082F04U := by
  have hBridge1 : q11EdgeS000G034082X = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007868477294095732321 : Int) * 2 + (9 : Int) * 1250875650505354645000) * (1250875650505354645000 : Int) = (8636808904568191634821 : Int) * 1250875650505354645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G034082X + frequencyEdge 4) = N3.frac (8636808904568191634821) (1250875650505354645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G034082F04U = N3.frac (8636808904568191634821) (1250875650505354645000) := rfl
  have hInt9 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8636808904568191634821 : Int) * 1250875650505354645000 = (8636808904568191634821 : Int) * 1250875650505354645000 := rfl
  have hBridge12 : (q11EdgeS000G034082X + frequencyEdge 4) = q11EdgeS000G034082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G034082F04LogArgument_exact : q11EdgeS000G034082F04U ^ 2 + q11EdgeS000G034082Y ^ 2 = q11EdgeS000G034082F04LogArgument := by
  have hBridge1 : q11EdgeS000G034082F04U = N3.frac (8636808904568191634821) (1250875650505354645000) := rfl
  have hInt2 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8636808904568191634821 : Int) * (8636808904568191634821 : Int) * (1564689893027194140345171817223076025000000 : Int) = (74594468054028406357923500226248560619702041 : Int) * 1250875650505354645000 * 1250875650505354645000 := rfl
  have hBridge6 : (q11EdgeS000G034082F04U * q11EdgeS000G034082F04U) = N3.frac (74594468054028406357923500226248560619702041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F04U ^ 2) = (q11EdgeS000G034082F04U * q11EdgeS000G034082F04U) := pow_two q11EdgeS000G034082F04U
  have hBridge8 : (q11EdgeS000G034082F04U ^ 2) = N3.frac (74594468054028406357923500226248560619702041) (1564689893027194140345171817223076025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((74594468054028406357923500226248560619702041 : Int) * 62587595721087765613806872688923041 + (229599940756514692225000000000000 : Int) * 1564689893027194140345171817223076025000000) * (1564689893027194140345171817223076025000000 : Int) = (74600208052547319225229125226248560619702041 : Int) * 1564689893027194140345171817223076025000000 * 62587595721087765613806872688923041 := rfl
  have hBridge21 : ((q11EdgeS000G034082F04U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = N3.frac (74600208052547319225229125226248560619702041) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G034082F04LogArgument = N3.frac (74600208052547319225229125226248560619702041) (1564689893027194140345171817223076025000000) := rfl
  have hInt23 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74600208052547319225229125226248560619702041 : Int) * 1564689893027194140345171817223076025000000 = (74600208052547319225229125226248560619702041 : Int) * 1564689893027194140345171817223076025000000 := rfl
  have hBridge26 : ((q11EdgeS000G034082F04U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = q11EdgeS000G034082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G034082F04AtanArgument_exact : q11EdgeS000G034082F04U / q11EdgeS000G034082Y = q11EdgeS000G034082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G034082F04U = N3.frac (8636808904568191634821) (1250875650505354645000) := rfl
  have hBridge2 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15152555585000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8636808904568191634821 : Int) * 250175130101070929 * (75762777925000000000 : Int) = (8636808904568191634821 : Int) * 1250875650505354645000 * (15152555585000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G034082F04U / q11EdgeS000G034082Y) = N3.frac (8636808904568191634821) (75762777925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G034082F04AtanArgument = N3.frac (8636808904568191634821) (75762777925000000000) := rfl
  have hInt10 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8636808904568191634821 : Int) * 75762777925000000000 = (8636808904568191634821 : Int) * 75762777925000000000 := rfl
  have hBridge13 : (q11EdgeS000G034082F04U / q11EdgeS000G034082Y) = q11EdgeS000G034082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G034082F04LogK : Int := 6
def q11EdgeS000G034082F04LogDown : Rat := ((819089981441 : Rat) / 1099511627776)
def q11EdgeS000G034082F04LogUp : Rat := ((409544990721 : Rat) / 549755813888)
def q11EdgeS000G034082F04LogY : Rat := ((-280421646335 : Rat) / 1918601609217)
theorem q11EdgeS000G034082F04LogK_exact : logRed q11EdgeS000G034082F04LogArgument = q11EdgeS000G034082F04LogK := by
  have hBridge1 : q11EdgeS000G034082F04LogArgument = N3.frac (74600208052547319225229125226248560619702041) (1564689893027194140345171817223076025000000) := rfl
  have hInt2 : (1564689893027194140345171817223076025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-402685061167428229390198028696492071044439 : Int) * 74600208052547319225229125226248560619702041 + (19198941257698013705349411651523040775518874 : Int) * 1564689893027194140345171817223076025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G034082F04LogArgument.num = (74600208052547319225229125226248560619702041 : Int) ∧ q11EdgeS000G034082F04LogArgument.den = (1564689893027194140345171817223076025000000 : Nat) := N3.canonical hInt2 (-402685061167428229390198028696492071044439) (19198941257698013705349411651523040775518874) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74600208052547319225229125226248560619702041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74600208052547319225229125226248560619702041 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74600208052547319225229125226248560619702041 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564689893027194140345171817223076025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564689893027194140345171817223076025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564689893027194140345171817223076025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50070076576870212491045498151138432800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74600208052547319225229125226248560619702041 : Int) * 1 * (50070076576870212491045498151138432800000000 : Int) = (74600208052547319225229125226248560619702041 : Int) * 1564689893027194140345171817223076025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G034082F04LogArgument / pow2z (5 : Int)) = N3.frac (74600208052547319225229125226248560619702041) (50070076576870212491045498151138432800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50070076576870212491045498151138432800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50070076576870212491045498151138432799999999 rfl
  have hInt41 : (4 : Int) * 50070076576870212491045498151138432800000000 < (74600208052547319225229125226248560619702041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23520317850161107711505383074191950659106122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G034082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G034082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G034082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74600208052547319225229125226248560619702041 : Int) - (Nat.log2 1564689893027194140345171817223076025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G034082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G034082F04LogDown_exact : rdn (q11EdgeS000G034082F04LogArgument / pow2z q11EdgeS000G034082F04LogK) = q11EdgeS000G034082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G034082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G034082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F04LogArgument = N3.frac (74600208052547319225229125226248560619702041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100140153153740424982090996302276865600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74600208052547319225229125226248560619702041 : Int) * 1 * (100140153153740424982090996302276865600000000 : Int) = (74600208052547319225229125226248560619702041 : Int) * 1564689893027194140345171817223076025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F04LogArgument / pow2z q11EdgeS000G034082F04LogK) = N3.frac (74600208052547319225229125226248560619702041) (100140153153740424982090996302276865600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100140153153740424982090996302276865600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819089981441 : Int) * 100140153153740424982090996302276865600000000 ≤ (74600208052547319225229125226248560619702041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88423586284407725471941698597951066419490816 rfl
  have hInt18 : (74600208052547319225229125226248560619702041 : Int) * 1099511627776 < ((819089981441 : Int)+1) * 100140153153740424982090996302276865600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11716566869332699510149297704325799180509183 rfl
  have hBridge19 : (rdn (q11EdgeS000G034082F04LogArgument / pow2z q11EdgeS000G034082F04LogK)) = N3.frac (819089981441) 1099511627776 := root129_rdn_cert (819089981441 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082F04LogDown = N3.frac (819089981441) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819089981441 : Int) * 1099511627776 = (819089981441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G034082F04LogArgument / pow2z q11EdgeS000G034082F04LogK)) = q11EdgeS000G034082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082F04LogUp_exact : rup (q11EdgeS000G034082F04LogArgument / pow2z q11EdgeS000G034082F04LogK) = q11EdgeS000G034082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G034082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G034082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F04LogArgument = N3.frac (74600208052547319225229125226248560619702041) (1564689893027194140345171817223076025000000) := rfl
  have hInt10 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100140153153740424982090996302276865600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74600208052547319225229125226248560619702041 : Int) * 1 * (100140153153740424982090996302276865600000000 : Int) = (74600208052547319225229125226248560619702041 : Int) * 1564689893027194140345171817223076025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F04LogArgument / pow2z q11EdgeS000G034082F04LogK) = N3.frac (74600208052547319225229125226248560619702041) (100140153153740424982090996302276865600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100140153153740424982090996302276865600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819089981442 : Int)-1) * 100140153153740424982090996302276865600000000 < (74600208052547319225229125226248560619702041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88423586284407725471941698597951066419490815 rfl
  have hInt18 : (74600208052547319225229125226248560619702041 : Int) * 1099511627776 ≤ (819089981442 : Int) * 100140153153740424982090996302276865600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11716566869332699510149297704325799180509184 rfl
  have hBridge19 : (rup (q11EdgeS000G034082F04LogArgument / pow2z q11EdgeS000G034082F04LogK)) = N3.frac (819089981442) 1099511627776 := root129_rup_cert (819089981442 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082F04LogUp = N3.frac (409544990721) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819089981442 : Int) * 549755813888 = (409544990721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G034082F04LogArgument / pow2z q11EdgeS000G034082F04LogK)) = q11EdgeS000G034082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082F04LogY_exact : logCoordinate q11EdgeS000G034082F04LogDown = q11EdgeS000G034082F04LogY := by
  have hBridge1 : q11EdgeS000G034082F04LogDown = N3.frac (819089981441) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819089981441 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280421646335 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G034082F04LogDown - (1 : Rat)) = N3.frac (-280421646335) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819089981441 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918601609217 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G034082F04LogDown + (1 : Rat)) = N3.frac (1918601609217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280421646335 : Int) * 1099511627776 * (1918601609217 : Int) = (-280421646335 : Int) * 1099511627776 * (1918601609217 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G034082F04LogDown - (1 : Rat)) / (q11EdgeS000G034082F04LogDown + (1 : Rat))) = N3.frac (-280421646335) (1918601609217) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G034082F04LogDown = ((q11EdgeS000G034082F04LogDown - (1 : Rat)) / (q11EdgeS000G034082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G034082F04LogDown = N3.frac (-280421646335) (1918601609217) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G034082F04LogY = N3.frac (-280421646335) (1918601609217) := rfl
  have hInt23 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280421646335 : Int) * 1918601609217 = (-280421646335 : Int) * 1918601609217 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G034082F04LogDown = q11EdgeS000G034082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G034082F04LogH0 : Rat := ((17471857203834063278749056981747056740957997106534707900901698074646424613353186941757862321601099785092512955465705375896116 : Rat) / 17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191)
def q11EdgeS000G034082F04LogH1 : Rat := ((1591267306548177862312097357587947210570100040834339220321248406166594014481058157503492734414109893 : Rat) / 4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519)
def q11EdgeS000G034082F04LogH2 : Rat := ((1300066207408562640598695621027457325544748701602329857730452452701734718496 : Rat) / 6401006985789300913553595301124579302251138095465017969207987260191027309355)
def q11EdgeS000G034082F04LogH3 : Rat := ((50523257879865776795516011857221302130767504185277 : Rat) / 347783271171061044583185475641620626152827301942639)
def q11EdgeS000G034082F04LogH4 : Rat := ((1525891858569991412713852 : Rat) / 13497117827930227257627993)
def q11EdgeS000G034082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082F04LogP1 : Rat := ((78636299733231818932225 : Rat) / 3681032134890061979353089)
def q11EdgeS000G034082F04LogP2 : Rat := ((6183667635734674637365511965209187939143450625 : Rat) / 13549997578093287451292940609413790629330933841921)
def q11EdgeS000G034082F04LogP3 : Rat := ((486260741654316827673657782901029432898828201928197766129989508890625 : Rat) / 49877976512643903222495547800970747809749128016610529630192108520969043969)
def q11EdgeS000G034082F04LogP4 : Rat := ((38237745429232460780204702831726749437679443057287111722123601953531540252204601831812890625 : Rat) / 183602434366333955562162979000678146821045511101775230080881510796046185226099271524346593416970241)
def q11EdgeS000G034082F04LogP5 : Rat := ((3006874810696138759361440088331234775362524217132948174890142358236167511455854089417484999959527846465678212890625 : Rat) / 675846460946518764345794771657194794885206071636051139016176930455098369743054578718318605280016759344601213211571544424449)
def q11EdgeS000G034082F04LogP6 : Rat := ((236449508874206252374854790364662578845515634601678014691913002926068024990203805159829065378083085648770648559577799109125875918212890625 : Rat) / 2487812540995856865759682697842724571043130629757903042460270398000544555514290349388600428599047098719145809242318532003523516546338077973855272961)
theorem q11EdgeS000G034082F04LogH6_exact : hsum (q11EdgeS000G034082F04LogY ^ 2) 6 0 = q11EdgeS000G034082F04LogH6 := by
  have hBridge1 : q11EdgeS000G034082F04LogY = N3.frac (-280421646335) (1918601609217) := rfl
  have hInt2 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280421646335 : Int) * (-280421646335 : Int) * (3681032134890061979353089 : Int) = (78636299733231818932225 : Int) * 1918601609217 * 1918601609217 := rfl
  have hBridge6 : (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) = N3.frac (78636299733231818932225) (3681032134890061979353089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F04LogY ^ 2) = (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) := pow_two q11EdgeS000G034082F04LogY
  have hBridge8 : (q11EdgeS000G034082F04LogY ^ 2) = N3.frac (78636299733231818932225) (3681032134890061979353089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G034082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G034082F04LogH5_exact : hsum (q11EdgeS000G034082F04LogY ^ 2) 5 1 = q11EdgeS000G034082F04LogH5 := by
  have hBridge1 : q11EdgeS000G034082F04LogY = N3.frac (-280421646335) (1918601609217) := rfl
  have hInt2 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280421646335 : Int) * (-280421646335 : Int) * (3681032134890061979353089 : Int) = (78636299733231818932225 : Int) * 1918601609217 * 1918601609217 := rfl
  have hBridge6 : (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) = N3.frac (78636299733231818932225) (3681032134890061979353089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F04LogY ^ 2) = (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) := pow_two q11EdgeS000G034082F04LogY
  have hBridge8 : (q11EdgeS000G034082F04LogY ^ 2) = N3.frac (78636299733231818932225) (3681032134890061979353089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78636299733231818932225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3681032134890061979353089 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH6)) = q11EdgeS000G034082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F04LogY ^ 2) 5 0 q11EdgeS000G034082F04LogH6 q11EdgeS000G034082F04LogH5 q11EdgeS000G034082F04LogH6_exact hBridge32
theorem q11EdgeS000G034082F04LogH4_exact : hsum (q11EdgeS000G034082F04LogY ^ 2) 4 2 = q11EdgeS000G034082F04LogH4 := by
  have hBridge1 : q11EdgeS000G034082F04LogY = N3.frac (-280421646335) (1918601609217) := rfl
  have hInt2 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280421646335 : Int) * (-280421646335 : Int) * (3681032134890061979353089 : Int) = (78636299733231818932225 : Int) * 1918601609217 * 1918601609217 := rfl
  have hBridge6 : (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) = N3.frac (78636299733231818932225) (3681032134890061979353089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F04LogY ^ 2) = (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) := pow_two q11EdgeS000G034082F04LogY
  have hBridge8 : (q11EdgeS000G034082F04LogY ^ 2) = N3.frac (78636299733231818932225) (3681032134890061979353089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F04LogH4 = N3.frac (1525891858569991412713852) (13497117827930227257627993) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40491353483790681772883979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78636299733231818932225 : Int) * (1 : Int) * (40491353483790681772883979 : Int) = (78636299733231818932225 : Int) * 3681032134890061979353089 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH5) = N3.frac (78636299733231818932225) (40491353483790681772883979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40491353483790681772883979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13497117827930227257627993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40491353483790681772883979 + (78636299733231818932225 : Int) * 9) * (13497117827930227257627993 : Int) = (1525891858569991412713852 : Int) * 9 * 40491353483790681772883979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH5)) = N3.frac (1525891858569991412713852) (13497117827930227257627993) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13497117827930227257627993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13497117827930227257627993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1525891858569991412713852 : Int) * 13497117827930227257627993 = (1525891858569991412713852 : Int) * 13497117827930227257627993 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH5)) = q11EdgeS000G034082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F04LogY ^ 2) 4 1 q11EdgeS000G034082F04LogH5 q11EdgeS000G034082F04LogH4 q11EdgeS000G034082F04LogH5_exact hBridge32
theorem q11EdgeS000G034082F04LogH3_exact : hsum (q11EdgeS000G034082F04LogY ^ 2) 3 3 = q11EdgeS000G034082F04LogH3 := by
  have hBridge1 : q11EdgeS000G034082F04LogY = N3.frac (-280421646335) (1918601609217) := rfl
  have hInt2 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280421646335 : Int) * (-280421646335 : Int) * (3681032134890061979353089 : Int) = (78636299733231818932225 : Int) * 1918601609217 * 1918601609217 := rfl
  have hBridge6 : (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) = N3.frac (78636299733231818932225) (3681032134890061979353089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F04LogY ^ 2) = (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) := pow_two q11EdgeS000G034082F04LogY
  have hBridge8 : (q11EdgeS000G034082F04LogY ^ 2) = N3.frac (78636299733231818932225) (3681032134890061979353089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F04LogH3 = N3.frac (50523257879865776795516011857221302130767504185277) (347783271171061044583185475641620626152827301942639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F04LogH4 = N3.frac (1525891858569991412713852) (13497117827930227257627993) := rfl
  have hInt19 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13497117827930227257627993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49683324453008720654740782234517232307546757420377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78636299733231818932225 : Int) * (1525891858569991412713852 : Int) * (49683324453008720654740782234517232307546757420377 : Int) = (119990489551008020110747088957724260460106680700 : Int) * 3681032134890061979353089 * 13497117827930227257627993 := rfl
  have hBridge23 : ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH4) = N3.frac (119990489551008020110747088957724260460106680700) (49683324453008720654740782234517232307546757420377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49683324453008720654740782234517232307546757420377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (347783271171061044583185475641620626152827301942639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49683324453008720654740782234517232307546757420377 + (119990489551008020110747088957724260460106680700 : Int) * 7) * (347783271171061044583185475641620626152827301942639 : Int) = (50523257879865776795516011857221302130767504185277 : Int) * 7 * 49683324453008720654740782234517232307546757420377 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH4)) = N3.frac (50523257879865776795516011857221302130767504185277) (347783271171061044583185475641620626152827301942639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (347783271171061044583185475641620626152827301942639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (347783271171061044583185475641620626152827301942639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50523257879865776795516011857221302130767504185277 : Int) * 347783271171061044583185475641620626152827301942639 = (50523257879865776795516011857221302130767504185277 : Int) * 347783271171061044583185475641620626152827301942639 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH4)) = q11EdgeS000G034082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F04LogY ^ 2) 3 2 q11EdgeS000G034082F04LogH4 q11EdgeS000G034082F04LogH3 q11EdgeS000G034082F04LogH4_exact hBridge32
theorem q11EdgeS000G034082F04LogH2_exact : hsum (q11EdgeS000G034082F04LogY ^ 2) 2 4 = q11EdgeS000G034082F04LogH2 := by
  have hBridge1 : q11EdgeS000G034082F04LogY = N3.frac (-280421646335) (1918601609217) := rfl
  have hInt2 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280421646335 : Int) * (-280421646335 : Int) * (3681032134890061979353089 : Int) = (78636299733231818932225 : Int) * 1918601609217 * 1918601609217 := rfl
  have hBridge6 : (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) = N3.frac (78636299733231818932225) (3681032134890061979353089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F04LogY ^ 2) = (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) := pow_two q11EdgeS000G034082F04LogY
  have hBridge8 : (q11EdgeS000G034082F04LogY ^ 2) = N3.frac (78636299733231818932225) (3681032134890061979353089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F04LogH2 = N3.frac (1300066207408562640598695621027457325544748701602329857730452452701734718496) (6401006985789300913553595301124579302251138095465017969207987260191027309355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F04LogH3 = N3.frac (50523257879865776795516011857221302130767504185277) (347783271171061044583185475641620626152827301942639) := rfl
  have hInt19 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (347783271171061044583185475641620626152827301942639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1280201397157860182710719060224915860450227619093003593841597452038205461871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78636299733231818932225 : Int) * (50523257879865776795516011857221302130767504185277 : Int) * (1280201397157860182710719060224915860450227619093003593841597452038205461871 : Int) = (3972962050140491577595312160508293018904216501865252777771000132705851325 : Int) * 3681032134890061979353089 * 347783271171061044583185475641620626152827301942639 := rfl
  have hBridge23 : ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH3) = N3.frac (3972962050140491577595312160508293018904216501865252777771000132705851325) (1280201397157860182710719060224915860450227619093003593841597452038205461871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1280201397157860182710719060224915860450227619093003593841597452038205461871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6401006985789300913553595301124579302251138095465017969207987260191027309355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1280201397157860182710719060224915860450227619093003593841597452038205461871 + (3972962050140491577595312160508293018904216501865252777771000132705851325 : Int) * 5) * (6401006985789300913553595301124579302251138095465017969207987260191027309355 : Int) = (1300066207408562640598695621027457325544748701602329857730452452701734718496 : Int) * 5 * 1280201397157860182710719060224915860450227619093003593841597452038205461871 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH3)) = N3.frac (1300066207408562640598695621027457325544748701602329857730452452701734718496) (6401006985789300913553595301124579302251138095465017969207987260191027309355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6401006985789300913553595301124579302251138095465017969207987260191027309355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6401006985789300913553595301124579302251138095465017969207987260191027309355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1300066207408562640598695621027457325544748701602329857730452452701734718496 : Int) * 6401006985789300913553595301124579302251138095465017969207987260191027309355 = (1300066207408562640598695621027457325544748701602329857730452452701734718496 : Int) * 6401006985789300913553595301124579302251138095465017969207987260191027309355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH3)) = q11EdgeS000G034082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F04LogY ^ 2) 2 3 q11EdgeS000G034082F04LogH3 q11EdgeS000G034082F04LogH2 q11EdgeS000G034082F04LogH3_exact hBridge32
theorem q11EdgeS000G034082F04LogH1_exact : hsum (q11EdgeS000G034082F04LogY ^ 2) 1 5 = q11EdgeS000G034082F04LogH1 := by
  have hBridge1 : q11EdgeS000G034082F04LogY = N3.frac (-280421646335) (1918601609217) := rfl
  have hInt2 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280421646335 : Int) * (-280421646335 : Int) * (3681032134890061979353089 : Int) = (78636299733231818932225 : Int) * 1918601609217 * 1918601609217 := rfl
  have hBridge6 : (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) = N3.frac (78636299733231818932225) (3681032134890061979353089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F04LogY ^ 2) = (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) := pow_two q11EdgeS000G034082F04LogY
  have hBridge8 : (q11EdgeS000G034082F04LogY ^ 2) = N3.frac (78636299733231818932225) (3681032134890061979353089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F04LogH1 = N3.frac (1591267306548177862312097357587947210570100040834339220321248406166594014481058157503492734414109893) (4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F04LogH2 = N3.frac (1300066207408562640598695621027457325544748701602329857730452452701734718496) (6401006985789300913553595301124579302251138095465017969207987260191027309355) := rfl
  have hInt19 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6401006985789300913553595301124579302251138095465017969207987260191027309355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78636299733231818932225 : Int) * (1300066207408562640598695621027457325544748701602329857730452452701734718496 : Int) * (4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519 : Int) = (20446479191765131391369648359923065545599556963595585184817702689309985324431056684082990735586720 : Int) * 3681032134890061979353089 * 6401006985789300913553595301124579302251138095465017969207987260191027309355 := rfl
  have hBridge23 : ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH2) = N3.frac (20446479191765131391369648359923065545599556963595585184817702689309985324431056684082990735586720) (4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519 + (20446479191765131391369648359923065545599556963595585184817702689309985324431056684082990735586720 : Int) * 3) * (4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519 : Int) = (1591267306548177862312097357587947210570100040834339220321248406166594014481058157503492734414109893 : Int) * 3 * 4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH2)) = N3.frac (1591267306548177862312097357587947210570100040834339220321248406166594014481058157503492734414109893) (4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1591267306548177862312097357587947210570100040834339220321248406166594014481058157503492734414109893 : Int) * 4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519 = (1591267306548177862312097357587947210570100040834339220321248406166594014481058157503492734414109893 : Int) * 4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH2)) = q11EdgeS000G034082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F04LogY ^ 2) 1 4 q11EdgeS000G034082F04LogH2 q11EdgeS000G034082F04LogH1 q11EdgeS000G034082F04LogH2_exact hBridge32
theorem q11EdgeS000G034082F04LogH0_exact : hsum (q11EdgeS000G034082F04LogY ^ 2) 0 6 = q11EdgeS000G034082F04LogH0 := by
  have hBridge1 : q11EdgeS000G034082F04LogY = N3.frac (-280421646335) (1918601609217) := rfl
  have hInt2 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280421646335 : Int) * (-280421646335 : Int) * (3681032134890061979353089 : Int) = (78636299733231818932225 : Int) * 1918601609217 * 1918601609217 := rfl
  have hBridge6 : (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) = N3.frac (78636299733231818932225) (3681032134890061979353089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F04LogY ^ 2) = (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) := pow_two q11EdgeS000G034082F04LogY
  have hBridge8 : (q11EdgeS000G034082F04LogY ^ 2) = N3.frac (78636299733231818932225) (3681032134890061979353089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082F04LogH0 = N3.frac (17471857203834063278749056981747056740957997106534707900901698074646424613353186941757862321601099785092512955465705375896116) (17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082F04LogH1 = N3.frac (1591267306548177862312097357587947210570100040834339220321248406166594014481058157503492734414109893) (4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519) := rfl
  have hInt19 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78636299733231818932225 : Int) * (1591267306548177862312097357587947210570100040834339220321248406166594014481058157503492734414109893 : Int) * (17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191 : Int) = (125131372873414993873657842545723672237707934542728666153156859632233123281452754654351452747336295247748483035369069001925 : Int) * 3681032134890061979353089 * 4712462482069238192762183127684072435073501451612230905409292110431852087469881302458229231035569519 := rfl
  have hBridge23 : ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH1) = N3.frac (125131372873414993873657842545723672237707934542728666153156859632233123281452754654351452747336295247748483035369069001925) (17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191 + (125131372873414993873657842545723672237707934542728666153156859632233123281452754654351452747336295247748483035369069001925 : Int) * 1) * (17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191 : Int) = (17471857203834063278749056981747056740957997106534707900901698074646424613353186941757862321601099785092512955465705375896116 : Int) * 1 * 17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH1)) = N3.frac (17471857203834063278749056981747056740957997106534707900901698074646424613353186941757862321601099785092512955465705375896116) (17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17471857203834063278749056981747056740957997106534707900901698074646424613353186941757862321601099785092512955465705375896116 : Int) * 17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191 = (17471857203834063278749056981747056740957997106534707900901698074646424613353186941757862321601099785092512955465705375896116 : Int) * 17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082F04LogY ^ 2) * q11EdgeS000G034082F04LogH1)) = q11EdgeS000G034082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082F04LogY ^ 2) 0 5 q11EdgeS000G034082F04LogH1 q11EdgeS000G034082F04LogH0 q11EdgeS000G034082F04LogH1_exact hBridge32
theorem q11EdgeS000G034082F04LogP0_exact : (q11EdgeS000G034082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G034082F04LogP0 := by
  have hBridge1 : q11EdgeS000G034082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G034082F04LogP1_exact : (q11EdgeS000G034082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G034082F04LogP1 := by
  have hBridge1 : q11EdgeS000G034082F04LogP1 = N3.frac (78636299733231818932225) (3681032134890061979353089) := rfl
  have hBridge2 : q11EdgeS000G034082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082F04LogY = N3.frac (-280421646335) (1918601609217) := rfl
  have hInt4 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280421646335 : Int) * (-280421646335 : Int) * (3681032134890061979353089 : Int) = (78636299733231818932225 : Int) * 1918601609217 * 1918601609217 := rfl
  have hBridge8 : (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) = N3.frac (78636299733231818932225) (3681032134890061979353089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F04LogY ^ 2) = (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) := pow_two q11EdgeS000G034082F04LogY
  have hBridge10 : (q11EdgeS000G034082F04LogY ^ 2) = N3.frac (78636299733231818932225) (3681032134890061979353089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78636299733231818932225 : Int) * (3681032134890061979353089 : Int) = (78636299733231818932225 : Int) * 1 * 3681032134890061979353089 := rfl
  have hBridge15 : (q11EdgeS000G034082F04LogP0 * (q11EdgeS000G034082F04LogY ^ 2)) = N3.frac (78636299733231818932225) (3681032134890061979353089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78636299733231818932225 : Int) * 3681032134890061979353089 = (78636299733231818932225 : Int) * 3681032134890061979353089 := rfl
  have hBridge19 : (q11EdgeS000G034082F04LogP0 * (q11EdgeS000G034082F04LogY ^ 2)) = q11EdgeS000G034082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F04LogY ^ 2) 0 q11EdgeS000G034082F04LogP0 q11EdgeS000G034082F04LogP1 q11EdgeS000G034082F04LogP0_exact hBridge19
theorem q11EdgeS000G034082F04LogP2_exact : (q11EdgeS000G034082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G034082F04LogP2 := by
  have hBridge1 : q11EdgeS000G034082F04LogP2 = N3.frac (6183667635734674637365511965209187939143450625) (13549997578093287451292940609413790629330933841921) := rfl
  have hBridge2 : q11EdgeS000G034082F04LogP1 = N3.frac (78636299733231818932225) (3681032134890061979353089) := rfl
  have hBridge3 : q11EdgeS000G034082F04LogY = N3.frac (-280421646335) (1918601609217) := rfl
  have hInt4 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280421646335 : Int) * (-280421646335 : Int) * (3681032134890061979353089 : Int) = (78636299733231818932225 : Int) * 1918601609217 * 1918601609217 := rfl
  have hBridge8 : (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) = N3.frac (78636299733231818932225) (3681032134890061979353089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F04LogY ^ 2) = (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) := pow_two q11EdgeS000G034082F04LogY
  have hBridge10 : (q11EdgeS000G034082F04LogY ^ 2) = N3.frac (78636299733231818932225) (3681032134890061979353089) := hBridge9.trans hBridge8
  have hInt11 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13549997578093287451292940609413790629330933841921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78636299733231818932225 : Int) * (78636299733231818932225 : Int) * (13549997578093287451292940609413790629330933841921 : Int) = (6183667635734674637365511965209187939143450625 : Int) * 3681032134890061979353089 * 3681032134890061979353089 := rfl
  have hBridge15 : (q11EdgeS000G034082F04LogP1 * (q11EdgeS000G034082F04LogY ^ 2)) = N3.frac (6183667635734674637365511965209187939143450625) (13549997578093287451292940609413790629330933841921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13549997578093287451292940609413790629330933841921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13549997578093287451292940609413790629330933841921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6183667635734674637365511965209187939143450625 : Int) * 13549997578093287451292940609413790629330933841921 = (6183667635734674637365511965209187939143450625 : Int) * 13549997578093287451292940609413790629330933841921 := rfl
  have hBridge19 : (q11EdgeS000G034082F04LogP1 * (q11EdgeS000G034082F04LogY ^ 2)) = q11EdgeS000G034082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F04LogY ^ 2) 1 q11EdgeS000G034082F04LogP1 q11EdgeS000G034082F04LogP2 q11EdgeS000G034082F04LogP1_exact hBridge19
theorem q11EdgeS000G034082F04LogP3_exact : (q11EdgeS000G034082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G034082F04LogP3 := by
  have hBridge1 : q11EdgeS000G034082F04LogP3 = N3.frac (486260741654316827673657782901029432898828201928197766129989508890625) (49877976512643903222495547800970747809749128016610529630192108520969043969) := rfl
  have hBridge2 : q11EdgeS000G034082F04LogP2 = N3.frac (6183667635734674637365511965209187939143450625) (13549997578093287451292940609413790629330933841921) := rfl
  have hBridge3 : q11EdgeS000G034082F04LogY = N3.frac (-280421646335) (1918601609217) := rfl
  have hInt4 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280421646335 : Int) * (-280421646335 : Int) * (3681032134890061979353089 : Int) = (78636299733231818932225 : Int) * 1918601609217 * 1918601609217 := rfl
  have hBridge8 : (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) = N3.frac (78636299733231818932225) (3681032134890061979353089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F04LogY ^ 2) = (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) := pow_two q11EdgeS000G034082F04LogY
  have hBridge10 : (q11EdgeS000G034082F04LogY ^ 2) = N3.frac (78636299733231818932225) (3681032134890061979353089) := hBridge9.trans hBridge8
  have hInt11 : (13549997578093287451292940609413790629330933841921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49877976512643903222495547800970747809749128016610529630192108520969043969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6183667635734674637365511965209187939143450625 : Int) * (78636299733231818932225 : Int) * (49877976512643903222495547800970747809749128016610529630192108520969043969 : Int) = (486260741654316827673657782901029432898828201928197766129989508890625 : Int) * 13549997578093287451292940609413790629330933841921 * 3681032134890061979353089 := rfl
  have hBridge15 : (q11EdgeS000G034082F04LogP2 * (q11EdgeS000G034082F04LogY ^ 2)) = N3.frac (486260741654316827673657782901029432898828201928197766129989508890625) (49877976512643903222495547800970747809749128016610529630192108520969043969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49877976512643903222495547800970747809749128016610529630192108520969043969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49877976512643903222495547800970747809749128016610529630192108520969043969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (486260741654316827673657782901029432898828201928197766129989508890625 : Int) * 49877976512643903222495547800970747809749128016610529630192108520969043969 = (486260741654316827673657782901029432898828201928197766129989508890625 : Int) * 49877976512643903222495547800970747809749128016610529630192108520969043969 := rfl
  have hBridge19 : (q11EdgeS000G034082F04LogP2 * (q11EdgeS000G034082F04LogY ^ 2)) = q11EdgeS000G034082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F04LogY ^ 2) 2 q11EdgeS000G034082F04LogP2 q11EdgeS000G034082F04LogP3 q11EdgeS000G034082F04LogP2_exact hBridge19
theorem q11EdgeS000G034082F04LogP4_exact : (q11EdgeS000G034082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G034082F04LogP4 := by
  have hBridge1 : q11EdgeS000G034082F04LogP4 = N3.frac (38237745429232460780204702831726749437679443057287111722123601953531540252204601831812890625) (183602434366333955562162979000678146821045511101775230080881510796046185226099271524346593416970241) := rfl
  have hBridge2 : q11EdgeS000G034082F04LogP3 = N3.frac (486260741654316827673657782901029432898828201928197766129989508890625) (49877976512643903222495547800970747809749128016610529630192108520969043969) := rfl
  have hBridge3 : q11EdgeS000G034082F04LogY = N3.frac (-280421646335) (1918601609217) := rfl
  have hInt4 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280421646335 : Int) * (-280421646335 : Int) * (3681032134890061979353089 : Int) = (78636299733231818932225 : Int) * 1918601609217 * 1918601609217 := rfl
  have hBridge8 : (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) = N3.frac (78636299733231818932225) (3681032134890061979353089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F04LogY ^ 2) = (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) := pow_two q11EdgeS000G034082F04LogY
  have hBridge10 : (q11EdgeS000G034082F04LogY ^ 2) = N3.frac (78636299733231818932225) (3681032134890061979353089) := hBridge9.trans hBridge8
  have hInt11 : (49877976512643903222495547800970747809749128016610529630192108520969043969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183602434366333955562162979000678146821045511101775230080881510796046185226099271524346593416970241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (486260741654316827673657782901029432898828201928197766129989508890625 : Int) * (78636299733231818932225 : Int) * (183602434366333955562162979000678146821045511101775230080881510796046185226099271524346593416970241 : Int) = (38237745429232460780204702831726749437679443057287111722123601953531540252204601831812890625 : Int) * 49877976512643903222495547800970747809749128016610529630192108520969043969 * 3681032134890061979353089 := rfl
  have hBridge15 : (q11EdgeS000G034082F04LogP3 * (q11EdgeS000G034082F04LogY ^ 2)) = N3.frac (38237745429232460780204702831726749437679443057287111722123601953531540252204601831812890625) (183602434366333955562162979000678146821045511101775230080881510796046185226099271524346593416970241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183602434366333955562162979000678146821045511101775230080881510796046185226099271524346593416970241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183602434366333955562162979000678146821045511101775230080881510796046185226099271524346593416970241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38237745429232460780204702831726749437679443057287111722123601953531540252204601831812890625 : Int) * 183602434366333955562162979000678146821045511101775230080881510796046185226099271524346593416970241 = (38237745429232460780204702831726749437679443057287111722123601953531540252204601831812890625 : Int) * 183602434366333955562162979000678146821045511101775230080881510796046185226099271524346593416970241 := rfl
  have hBridge19 : (q11EdgeS000G034082F04LogP3 * (q11EdgeS000G034082F04LogY ^ 2)) = q11EdgeS000G034082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F04LogY ^ 2) 3 q11EdgeS000G034082F04LogP3 q11EdgeS000G034082F04LogP4 q11EdgeS000G034082F04LogP3_exact hBridge19
theorem q11EdgeS000G034082F04LogP5_exact : (q11EdgeS000G034082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G034082F04LogP5 := by
  have hBridge1 : q11EdgeS000G034082F04LogP5 = N3.frac (3006874810696138759361440088331234775362524217132948174890142358236167511455854089417484999959527846465678212890625) (675846460946518764345794771657194794885206071636051139016176930455098369743054578718318605280016759344601213211571544424449) := rfl
  have hBridge2 : q11EdgeS000G034082F04LogP4 = N3.frac (38237745429232460780204702831726749437679443057287111722123601953531540252204601831812890625) (183602434366333955562162979000678146821045511101775230080881510796046185226099271524346593416970241) := rfl
  have hBridge3 : q11EdgeS000G034082F04LogY = N3.frac (-280421646335) (1918601609217) := rfl
  have hInt4 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280421646335 : Int) * (-280421646335 : Int) * (3681032134890061979353089 : Int) = (78636299733231818932225 : Int) * 1918601609217 * 1918601609217 := rfl
  have hBridge8 : (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) = N3.frac (78636299733231818932225) (3681032134890061979353089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F04LogY ^ 2) = (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) := pow_two q11EdgeS000G034082F04LogY
  have hBridge10 : (q11EdgeS000G034082F04LogY ^ 2) = N3.frac (78636299733231818932225) (3681032134890061979353089) := hBridge9.trans hBridge8
  have hInt11 : (183602434366333955562162979000678146821045511101775230080881510796046185226099271524346593416970241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (675846460946518764345794771657194794885206071636051139016176930455098369743054578718318605280016759344601213211571544424449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38237745429232460780204702831726749437679443057287111722123601953531540252204601831812890625 : Int) * (78636299733231818932225 : Int) * (675846460946518764345794771657194794885206071636051139016176930455098369743054578718318605280016759344601213211571544424449 : Int) = (3006874810696138759361440088331234775362524217132948174890142358236167511455854089417484999959527846465678212890625 : Int) * 183602434366333955562162979000678146821045511101775230080881510796046185226099271524346593416970241 * 3681032134890061979353089 := rfl
  have hBridge15 : (q11EdgeS000G034082F04LogP4 * (q11EdgeS000G034082F04LogY ^ 2)) = N3.frac (3006874810696138759361440088331234775362524217132948174890142358236167511455854089417484999959527846465678212890625) (675846460946518764345794771657194794885206071636051139016176930455098369743054578718318605280016759344601213211571544424449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (675846460946518764345794771657194794885206071636051139016176930455098369743054578718318605280016759344601213211571544424449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (675846460946518764345794771657194794885206071636051139016176930455098369743054578718318605280016759344601213211571544424449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3006874810696138759361440088331234775362524217132948174890142358236167511455854089417484999959527846465678212890625 : Int) * 675846460946518764345794771657194794885206071636051139016176930455098369743054578718318605280016759344601213211571544424449 = (3006874810696138759361440088331234775362524217132948174890142358236167511455854089417484999959527846465678212890625 : Int) * 675846460946518764345794771657194794885206071636051139016176930455098369743054578718318605280016759344601213211571544424449 := rfl
  have hBridge19 : (q11EdgeS000G034082F04LogP4 * (q11EdgeS000G034082F04LogY ^ 2)) = q11EdgeS000G034082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F04LogY ^ 2) 4 q11EdgeS000G034082F04LogP4 q11EdgeS000G034082F04LogP5 q11EdgeS000G034082F04LogP4_exact hBridge19
theorem q11EdgeS000G034082F04LogP6_exact : (q11EdgeS000G034082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G034082F04LogP6 := by
  have hBridge1 : q11EdgeS000G034082F04LogP6 = N3.frac (236449508874206252374854790364662578845515634601678014691913002926068024990203805159829065378083085648770648559577799109125875918212890625) (2487812540995856865759682697842724571043130629757903042460270398000544555514290349388600428599047098719145809242318532003523516546338077973855272961) := rfl
  have hBridge2 : q11EdgeS000G034082F04LogP5 = N3.frac (3006874810696138759361440088331234775362524217132948174890142358236167511455854089417484999959527846465678212890625) (675846460946518764345794771657194794885206071636051139016176930455098369743054578718318605280016759344601213211571544424449) := rfl
  have hBridge3 : q11EdgeS000G034082F04LogY = N3.frac (-280421646335) (1918601609217) := rfl
  have hInt4 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280421646335 : Int) * (-280421646335 : Int) * (3681032134890061979353089 : Int) = (78636299733231818932225 : Int) * 1918601609217 * 1918601609217 := rfl
  have hBridge8 : (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) = N3.frac (78636299733231818932225) (3681032134890061979353089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F04LogY ^ 2) = (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) := pow_two q11EdgeS000G034082F04LogY
  have hBridge10 : (q11EdgeS000G034082F04LogY ^ 2) = N3.frac (78636299733231818932225) (3681032134890061979353089) := hBridge9.trans hBridge8
  have hInt11 : (675846460946518764345794771657194794885206071636051139016176930455098369743054578718318605280016759344601213211571544424449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2487812540995856865759682697842724571043130629757903042460270398000544555514290349388600428599047098719145809242318532003523516546338077973855272961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3006874810696138759361440088331234775362524217132948174890142358236167511455854089417484999959527846465678212890625 : Int) * (78636299733231818932225 : Int) * (2487812540995856865759682697842724571043130629757903042460270398000544555514290349388600428599047098719145809242318532003523516546338077973855272961 : Int) = (236449508874206252374854790364662578845515634601678014691913002926068024990203805159829065378083085648770648559577799109125875918212890625 : Int) * 675846460946518764345794771657194794885206071636051139016176930455098369743054578718318605280016759344601213211571544424449 * 3681032134890061979353089 := rfl
  have hBridge15 : (q11EdgeS000G034082F04LogP5 * (q11EdgeS000G034082F04LogY ^ 2)) = N3.frac (236449508874206252374854790364662578845515634601678014691913002926068024990203805159829065378083085648770648559577799109125875918212890625) (2487812540995856865759682697842724571043130629757903042460270398000544555514290349388600428599047098719145809242318532003523516546338077973855272961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2487812540995856865759682697842724571043130629757903042460270398000544555514290349388600428599047098719145809242318532003523516546338077973855272961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2487812540995856865759682697842724571043130629757903042460270398000544555514290349388600428599047098719145809242318532003523516546338077973855272961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236449508874206252374854790364662578845515634601678014691913002926068024990203805159829065378083085648770648559577799109125875918212890625 : Int) * 2487812540995856865759682697842724571043130629757903042460270398000544555514290349388600428599047098719145809242318532003523516546338077973855272961 = (236449508874206252374854790364662578845515634601678014691913002926068024990203805159829065378083085648770648559577799109125875918212890625 : Int) * 2487812540995856865759682697842724571043130629757903042460270398000544555514290349388600428599047098719145809242318532003523516546338077973855272961 := rfl
  have hBridge19 : (q11EdgeS000G034082F04LogP5 * (q11EdgeS000G034082F04LogY ^ 2)) = q11EdgeS000G034082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F04LogY ^ 2) 5 q11EdgeS000G034082F04LogP5 q11EdgeS000G034082F04LogP6 q11EdgeS000G034082F04LogP5_exact hBridge19
def q11EdgeS000G034082F04LogPositive : QI := ⟨((4249013914667 : Rat) / 1099511627776), ((1062253478683 : Rat) / 274877906944)⟩
theorem q11EdgeS000G034082F04LogPositive_exact : logPos q11EdgeS000G034082F04LogArgument q11EdgeS000G034082F04LogK = q11EdgeS000G034082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G034082F04LogArgument q11EdgeS000G034082F04LogK q11EdgeS000G034082F04LogDown q11EdgeS000G034082F04LogUp q11EdgeS000G034082F04LogY q11EdgeS000G034082F04LogH0 q11EdgeS000G034082F04LogP6 q11EdgeS000G034082F04LogPositive
    q11EdgeS000G034082F04LogDown_exact q11EdgeS000G034082F04LogUp_exact q11EdgeS000G034082F04LogY_exact q11EdgeS000G034082F04LogH0_exact q11EdgeS000G034082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F04LogDown = N3.frac (819089981441) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G034082F04LogUp = N3.frac (409544990721) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G034082F04LogY = N3.frac (-280421646335) (1918601609217) := rfl
  have hBridge7 : q11EdgeS000G034082F04LogH0 = N3.frac (17471857203834063278749056981747056740957997106534707900901698074646424613353186941757862321601099785092512955465705375896116) (17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191) := rfl
  have hBridge8 : q11EdgeS000G034082F04LogP6 = N3.frac (236449508874206252374854790364662578845515634601678014691913002926068024990203805159829065378083085648770648559577799109125875918212890625) (2487812540995856865759682697842724571043130629757903042460270398000544555514290349388600428599047098719145809242318532003523516546338077973855272961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819089981441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819089981440 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G034082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918601609217 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918601609216 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280421646335 : Int) * 1 < (0 : Int) * 1918601609217 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280421646334 rfl
  have hBridge16 : q11EdgeS000G034082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G034082F04LogY) = N3.frac (280421646335) (1918601609217) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280421646335) (1918601609217))
  have hInt18 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33281456093927201320363491830806854213798343652241391845205399379469476194343816290142669321133280475862886954327193269335695623949358447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280421646335 : Int) * (17471857203834063278749056981747056740957997106534707900901698074646424613353186941757862321601099785092512955465705375896116 : Int) * (33281456093927201320363491830806854213798343652241391845205399379469476194343816290142669321133280475862886954327193269335695623949358447 : Int) = (-4899486961629177698779378578150235695840101173698629176389186205089450113097966507026763511153645634882257173254009638140848874652134860 : Int) * 1918601609217 * 17346725830960648284875399139201333068720289171991979234748541215014191490071734187103510868853763489844764472430336306894191 := rfl
  have hBridge22 : (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogH0) = N3.frac (-4899486961629177698779378578150235695840101173698629176389186205089450113097966507026763511153645634882257173254009638140848874652134860) (33281456093927201320363491830806854213798343652241391845205399379469476194343816290142669321133280475862886954327193269335695623949358447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33281456093927201320363491830806854213798343652241391845205399379469476194343816290142669321133280475862886954327193269335695623949358447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33281456093927201320363491830806854213798343652241391845205399379469476194343816290142669321133280475862886954327193269335695623949358447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4899486961629177698779378578150235695840101173698629176389186205089450113097966507026763511153645634882257173254009638140848874652134860 : Int) * (33281456093927201320363491830806854213798343652241391845205399379469476194343816290142669321133280475862886954327193269335695623949358447 : Int) = (-9798973923258355397558757156300471391680202347397258352778372410178900226195933014053527022307291269764514346508019276281697749304269720 : Int) * 1 * 33281456093927201320363491830806854213798343652241391845205399379469476194343816290142669321133280475862886954327193269335695623949358447 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogH0)) = N3.frac (-9798973923258355397558757156300471391680202347397258352778372410178900226195933014053527022307291269764514346508019276281697749304269720) (33281456093927201320363491830806854213798343652241391845205399379469476194343816290142669321133280475862886954327193269335695623949358447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2487812540995856865759682697842724571043130629757903042460270398000544555514290349388600428599047098719145809242318532003523516546338077973855272961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4773121144584884766376325171280363336379056466567055404387735064392793843452025455376741954385547672475328209139974046998061333959906962549161549556435388481537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280421646335 : Int) * (236449508874206252374854790364662578845515634601678014691913002926068024990203805159829065378083085648770648559577799109125875918212890625 : Int) * (4773121144584884766376325171280363336379056466567055404387735064392793843452025455376741954385547672475328209139974046998061333959906962549161549556435388481537 : Int) = (66305560553607109707307283870619975366626237886984840833480562091121667855954873290100834320506408104045076837902502758696974447734188600081787109375 : Int) * 1918601609217 * 2487812540995856865759682697842724571043130629757903042460270398000544555514290349388600428599047098719145809242318532003523516546338077973855272961 := rfl
  have hBridge32 : ((-q11EdgeS000G034082F04LogY) * q11EdgeS000G034082F04LogP6) = N3.frac (66305560553607109707307283870619975366626237886984840833480562091121667855954873290100834320506408104045076837902502758696974447734188600081787109375) (4773121144584884766376325171280363336379056466567055404387735064392793843452025455376741954385547672475328209139974046998061333959906962549161549556435388481537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918601609217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280421646335 : Int) * (-280421646335 : Int) * (3681032134890061979353089 : Int) = (78636299733231818932225 : Int) * 1918601609217 * 1918601609217 := rfl
  have hBridge37 : (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) = N3.frac (78636299733231818932225) (3681032134890061979353089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G034082F04LogY ^ 2) = (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogY) := pow_two q11EdgeS000G034082F04LogY
  have hBridge39 : (q11EdgeS000G034082F04LogY ^ 2) = N3.frac (78636299733231818932225) (3681032134890061979353089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3681032134890061979353089 - (78636299733231818932225 : Int) * 1) * (3681032134890061979353089 : Int) = (3602395835156830160420864 : Int) * 1 * 3681032134890061979353089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G034082F04LogY ^ 2)) = N3.frac (3602395835156830160420864) (3681032134890061979353089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4773121144584884766376325171280363336379056466567055404387735064392793843452025455376741954385547672475328209139974046998061333959906962549161549556435388481537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3681032134890061979353089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4671155018989022919270174872972514220040919943015341924635958054104244339242432658418101699392836527963518576683169061584320036381936177672045876566942245978112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3602395835156830160420864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (66305560553607109707307283870619975366626237886984840833480562091121667855954873290100834320506408104045076837902502758696974447734188600081787109375 : Int) * 3681032134890061979353089 * (4671155018989022919270174872972514220040919943015341924635958054104244339242432658418101699392836527963518576683169061584320036381936177672045876566942245978112 : Int) = (66305560553607109707307283870619975366626237886984840833480562091121667855954873290100834320506408104045076837902502758696974447734188600081787109375 : Int) * 4773121144584884766376325171280363336379056466567055404387735064392793843452025455376741954385547672475328209139974046998061333959906962549161549556435388481537 * (3602395835156830160420864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G034082F04LogY) * q11EdgeS000G034082F04LogP6) / ((1 : Rat) - (q11EdgeS000G034082F04LogY ^ 2))) = N3.frac (66305560553607109707307283870619975366626237886984840833480562091121667855954873290100834320506408104045076837902502758696974447734188600081787109375) (4671155018989022919270174872972514220040919943015341924635958054104244339242432658418101699392836527963518576683169061584320036381936177672045876566942245978112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4671155018989022919270174872972514220040919943015341924635958054104244339242432658418101699392836527963518576683169061584320036381936177672045876566942245978112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2335577509494511459635087436486257110020459971507670962317979027052122169621216329209050849696418263981759288341584530792160018190968088836022938283471122989056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (66305560553607109707307283870619975366626237886984840833480562091121667855954873290100834320506408104045076837902502758696974447734188600081787109375 : Int) * (2335577509494511459635087436486257110020459971507670962317979027052122169621216329209050849696418263981759288341584530792160018190968088836022938283471122989056 : Int) = (66305560553607109707307283870619975366626237886984840833480562091121667855954873290100834320506408104045076837902502758696974447734188600081787109375 : Int) * 1 * 4671155018989022919270174872972514220040919943015341924635958054104244339242432658418101699392836527963518576683169061584320036381936177672045876566942245978112 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G034082F04LogY) * q11EdgeS000G034082F04LogP6) / ((1 : Rat) - (q11EdgeS000G034082F04LogY ^ 2)))) = N3.frac (66305560553607109707307283870619975366626237886984840833480562091121667855954873290100834320506408104045076837902502758696974447734188600081787109375) (2335577509494511459635087436486257110020459971507670962317979027052122169621216329209050849696418263981759288341584530792160018190968088836022938283471122989056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G034082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G034082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G034082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G034082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409544990721 : Int) * 1099511627776 - (819089981441 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G034082F04LogUp - q11EdgeS000G034082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819089981441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819089981441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819089981441 : Int) = (1 : Int) * 1099511627776 * (819089981441 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G034082F04LogUp - q11EdgeS000G034082F04LogDown) / q11EdgeS000G034082F04LogDown) = N3.frac (1) (819089981441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (33281456093927201320363491830806854213798343652241391845205399379469476194343816290142669321133280475862886954327193269335695623949358447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2335577509494511459635087436486257110020459971507670962317979027052122169621216329209050849696418263981759288341584530792160018190968088836022938283471122989056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9798973923258355397558757156300471391680202347397258352778372410178900226195933014053527022307291269764514346508019276281697749304269720 : Int) * 2335577509494511459635087436486257110020459971507670962317979027052122169621216329209050849696418263981759288341584530792160018190968088836022938283471122989056 - (66305560553607109707307283870619975366626237886984840833480562091121667855954873290100834320506408104045076837902502758696974447734188600081787109375 : Int) * 33281456093927201320363491830806854213798343652241391845205399379469476194343816290142669321133280475862886954327193269335695623949358447) * (179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312 : Int) = (-52949674280039953810817607808273866053318735047954685780143663354582928444127038116260474107778904548425414776578985739348827106120170944724530247857218664578995 : Int) * 33281456093927201320363491830806854213798343652241391845205399379469476194343816290142669321133280475862886954327193269335695623949358447 * 2335577509494511459635087436486257110020459971507670962317979027052122169621216329209050849696418263981759288341584530792160018190968088836022938283471122989056 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082F04LogY) * q11EdgeS000G034082F04LogP6) / ((1 : Rat) - (q11EdgeS000G034082F04LogY ^ 2))))) = N3.frac (-52949674280039953810817607808273866053318735047954685780143663354582928444127038116260474107778904548425414776578985739348827106120170944724530247857218664578995) (179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G034082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (85754140964068118282271257691117190109050473120732624100916092435366347818772152590321023667633155024812443352843288836954270077087661190211184619821203456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-52949674280039953810817607808273866053318735047954685780143663354582928444127038116260474107778904548425414776578985739348827106120170944724530247857218664578995 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312) * (85754140964068118282271257691117190109050473120732624100916092435366347818772152590321023667633155024812443352843288836954270077087661190211184619821203456000000000000000000000 : Int) = (331393073972028208777326887224216906081350692565426908302450861313844222922626552015325350560210446560940575640663574370193484238250797508220086847024179315116895378784560111537 : Int) * 179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082F04LogY) * q11EdgeS000G034082F04LogP6) / ((1 : Rat) - (q11EdgeS000G034082F04LogY ^ 2))))) + ((q11EdgeS000G034082F04LogK : Rat) * L2.lo)) = N3.frac (331393073972028208777326887224216906081350692565426908302450861313844222922626552015325350560210446560940575640663574370193484238250797508220086847024179315116895378784560111537) (85754140964068118282271257691117190109050473120732624100916092435366347818772152590321023667633155024812443352843288836954270077087661190211184619821203456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (33281456093927201320363491830806854213798343652241391845205399379469476194343816290142669321133280475862886954327193269335695623949358447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2335577509494511459635087436486257110020459971507670962317979027052122169621216329209050849696418263981759288341584530792160018190968088836022938283471122989056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9798973923258355397558757156300471391680202347397258352778372410178900226195933014053527022307291269764514346508019276281697749304269720 : Int) * 2335577509494511459635087436486257110020459971507670962317979027052122169621216329209050849696418263981759288341584530792160018190968088836022938283471122989056 + (66305560553607109707307283870619975366626237886984840833480562091121667855954873290100834320506408104045076837902502758696974447734188600081787109375 : Int) * 33281456093927201320363491830806854213798343652241391845205399379469476194343816290142669321133280475862886954327193269335695623949358447) * (179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312 : Int) = (-52949674269828897485562112913348544337243258841494245145547997866226921882094301266443423621103376063067427928556043906311841681280836879773465203444623449735245 : Int) * 33281456093927201320363491830806854213798343652241391845205399379469476194343816290142669321133280475862886954327193269335695623949358447 * 2335577509494511459635087436486257110020459971507670962317979027052122169621216329209050849696418263981759288341584530792160018190968088836022938283471122989056 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082F04LogY) * q11EdgeS000G034082F04LogP6) / ((1 : Rat) - (q11EdgeS000G034082F04LogY ^ 2))))) = N3.frac (-52949674269828897485562112913348544337243258841494245145547997866226921882094301266443423621103376063067427928556043906311841681280836879773465203444623449735245) (179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819089981441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-52949674269828897485562112913348544337243258841494245145547997866226921882094301266443423621103376063067427928556043906311841681280836879773465203444623449735245 : Int) * 819089981441 + (1 : Int) * 179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312) * (179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312 : Int) = (-52949674269609337397774576682115362821089896505533817096254666448515288036737593281928929314063128031976110227997667330031807877850025028483446168989512257192013 : Int) * 179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312 * 819089981441 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082F04LogY) * q11EdgeS000G034082F04LogP6) / ((1 : Rat) - (q11EdgeS000G034082F04LogY ^ 2))))) + ((q11EdgeS000G034082F04LogUp - q11EdgeS000G034082F04LogDown) / q11EdgeS000G034082F04LogDown)) = N3.frac (-52949674269609337397774576682115362821089896505533817096254666448515288036737593281928929314063128031976110227997667330031807877850025028483446168989512257192013) (179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G034082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (85754140964068118282271257691117190109050473120732624100916092435366347818772152590321023667633155024812443352843288836954270077087661190211184619821203456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-52949674269609337397774576682115362821089896505533817096254666448515288036737593281928929314063128031976110227997667330031807877850025028483446168989512257192013 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312) * (85754140964068118282271257691117190109050473120732624100916092435366347818772152590321023667633155024812443352843288836954270077087661190211184619821203456000000000000000000000 : Int) = (331393073977001914266543724122803640627335079456828923735151232776143657771402583101688964278281801646572845519595127088964747370100066406929890431729500467054964053581124051023 : Int) * 179839468231077382391901732609441797471575417806090664098484385083013407060833657349096915426624206326595465202302008870996321400704542840373766247827276470157312 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082F04LogY) * q11EdgeS000G034082F04LogP6) / ((1 : Rat) - (q11EdgeS000G034082F04LogY ^ 2))))) + ((q11EdgeS000G034082F04LogUp - q11EdgeS000G034082F04LogDown) / q11EdgeS000G034082F04LogDown)) + ((q11EdgeS000G034082F04LogK : Rat) * L2.hi)) = N3.frac (331393073977001914266543724122803640627335079456828923735151232776143657771402583101688964278281801646572845519595127088964747370100066406929890431729500467054964053581124051023) (85754140964068118282271257691117190109050473120732624100916092435366347818772152590321023667633155024812443352843288836954270077087661190211184619821203456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (85754140964068118282271257691117190109050473120732624100916092435366347818772152590321023667633155024812443352843288836954270077087661190211184619821203456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249013914667 : Int) * 85754140964068118282271257691117190109050473120732624100916092435366347818772152590321023667633155024812443352843288836954270077087661190211184619821203456000000000000000000000 ≤ (331393073972028208777326887224216906081350692565426908302450861313844222922626552015325350560210446560940575640663574370193484238250797508220086847024179315116895378784560111537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36293076746468147838524834490610038304894077925958273745296326035151560602512424454111660881232056154615266475827277360310634850638367717689082205056992494903784652166987251712 rfl
  have hInt115 : (331393073972028208777326887224216906081350692565426908302450861313844222922626552015325350560210446560940575640663574370193484238250797508220086847024179315116895378784560111537 : Int) * 1099511627776 < ((4249013914667 : Int)+1) * 85754140964068118282271257691117190109050473120732624100916092435366347818772152590321023667633155024812443352843288836954270077087661190211184619821203456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49461064217599970443746423200507151804156395194774350355619766400214787216259728136209362786401098870197176877016011476643635226449293472522102414764210961096215347833012748287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082F04LogY) * q11EdgeS000G034082F04LogP6) / ((1 : Rat) - (q11EdgeS000G034082F04LogY ^ 2))))) + ((q11EdgeS000G034082F04LogK : Rat) * L2.lo))) = N3.frac (4249013914667) 1099511627776 := root129_rdn_cert (4249013914667 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (85754140964068118282271257691117190109050473120732624100916092435366347818772152590321023667633155024812443352843288836954270077087661190211184619821203456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249013914732 : Int)-1) * 85754140964068118282271257691117190109050473120732624100916092435366347818772152590321023667633155024812443352843288836954270077087661190211184619821203456000000000000000000000 < (331393073977001914266543724122803640627335079456828923735151232776143657771402583101688964278281801646572845519595127088964747370100066406929890431729500467054964053581124051023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16675073573339331564164276834815426572450325414528737079375436674299641221529214447885323674343059304384869397206668506442705812975057212760823592769277078148987408082008014847 rfl
  have hInt119 : (331393073977001914266543724122803640627335079456828923735151232776143657771402583101688964278281801646572845519595127088964747370100066406929890431729500467054964053581124051023 : Int) * 1099511627776 ≤ (4249013914732 : Int) * 85754140964068118282271257691117190109050473120732624100916092435366347818772152590321023667633155024812443352843288836954270077087661190211184619821203456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69079067390728786718106980856301763536600147706203887021540655761066706597242938142435699993290095720427573955636620330511564264112603977450361027051926377851012591917991985152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082F04LogY) * q11EdgeS000G034082F04LogP6) / ((1 : Rat) - (q11EdgeS000G034082F04LogY ^ 2))))) + ((q11EdgeS000G034082F04LogUp - q11EdgeS000G034082F04LogDown) / q11EdgeS000G034082F04LogDown)) + ((q11EdgeS000G034082F04LogK : Rat) * L2.hi))) = N3.frac (4249013914732) 1099511627776 := root129_rup_cert (4249013914732 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G034082F04LogPositive.lo = N3.frac (4249013914667) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G034082F04LogPositive.hi = N3.frac (1062253478683) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249013914667 : Int) * 1099511627776 = (4249013914667 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082F04LogY) * q11EdgeS000G034082F04LogP6) / ((1 : Rat) - (q11EdgeS000G034082F04LogY ^ 2))))) + ((q11EdgeS000G034082F04LogK : Rat) * L2.lo))) = q11EdgeS000G034082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249013914732 : Int) * 274877906944 = (1062253478683 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G034082F04LogY * q11EdgeS000G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082F04LogY) * q11EdgeS000G034082F04LogP6) / ((1 : Rat) - (q11EdgeS000G034082F04LogY ^ 2))))) + ((q11EdgeS000G034082F04LogUp - q11EdgeS000G034082F04LogDown) / q11EdgeS000G034082F04LogDown)) + ((q11EdgeS000G034082F04LogK : Rat) * L2.hi))) = q11EdgeS000G034082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G034082F04LogValue : QI := ⟨((4249013914667 : Rat) / 1099511627776), ((1062253478683 : Rat) / 274877906944)⟩
theorem q11EdgeS000G034082F04LogValue_exact : logI q11EdgeS000G034082F04LogArgument = q11EdgeS000G034082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G034082F04LogArgument q11EdgeS000G034082F04LogK q11EdgeS000G034082F04LogPositive q11EdgeS000G034082F04LogValue q11EdgeS000G034082F04LogK_exact q11EdgeS000G034082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F04LogArgument = N3.frac (74600208052547319225229125226248560619702041) (1564689893027194140345171817223076025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564689893027194140345171817223076025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564689893027194140345171817223076024999999 rfl
  have hInt7 : (0 : Int) * 1564689893027194140345171817223076025000000 < (74600208052547319225229125226248560619702041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74600208052547319225229125226248560619702040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G034082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082F04LogPositive.lo = N3.frac (4249013914667) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G034082F04LogPositive.hi = N3.frac (1062253478683) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G034082F04LogValue.lo = N3.frac (4249013914667) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G034082F04LogValue.hi = N3.frac (1062253478683) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249013914667 : Int) * 1099511627776 = (4249013914667 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G034082F04LogPositive.lo = q11EdgeS000G034082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1062253478683 : Int) * 274877906944 = (1062253478683 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G034082F04LogPositive.hi = q11EdgeS000G034082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G034082F04AtanMagnitude : Rat := ((8636808904568191634821 : Rat) / 75762777925000000000)
def q11EdgeS000G034082F04AtanReduced : Rat := ((75762777925000000000 : Rat) / 8636808904568191634821)
def q11EdgeS000G034082F04AtanRatio : Rat := ((75762777925000000000 : Rat) / 8636808904568191634821)
def q11EdgeS000G034082F04AtanDown : Rat := ((4822501933 : Rat) / 549755813888)
def q11EdgeS000G034082F04AtanUp : Rat := ((9645003867 : Rat) / 1099511627776)
def q11EdgeS000G034082F04AtanIndex : Nat := 0
theorem q11EdgeS000G034082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G034082F04AtanArgument = q11EdgeS000G034082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G034082F04AtanArgument = N3.frac (8636808904568191634821) (75762777925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (0 : Int) * 75762777925000000000 ≤ (8636808904568191634821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8636808904568191634821 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G034082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G034082F04AtanMagnitude = N3.frac (8636808904568191634821) (75762777925000000000) := rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8636808904568191634821 : Int) * 75762777925000000000 = (8636808904568191634821 : Int) * 75762777925000000000 := rfl
  have hBridge11 : q11EdgeS000G034082F04AtanArgument = q11EdgeS000G034082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G034082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G034082F04AtanMagnitude = q11EdgeS000G034082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G034082F04AtanMagnitude = N3.frac (8636808904568191634821) (75762777925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt5 : (1 : Int) * 75762777925000000000 < (8636808904568191634821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8561046126643191634820 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G034082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (75762777925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8636808904568191634821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8636808904568191634821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 75762777925000000000 * (8636808904568191634821 : Int) = (75762777925000000000 : Int) * 1 * (8636808904568191634821 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G034082F04AtanMagnitude) = N3.frac (75762777925000000000) (8636808904568191634821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G034082F04AtanReduced = N3.frac (75762777925000000000) (8636808904568191634821) := rfl
  have hInt14 : (8636808904568191634821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8636808904568191634821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (75762777925000000000 : Int) * 8636808904568191634821 = (75762777925000000000 : Int) * 8636808904568191634821 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G034082F04AtanMagnitude) = q11EdgeS000G034082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G034082F04AtanIndex_exact : atIdx q11EdgeS000G034082F04AtanReduced = q11EdgeS000G034082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G034082F04AtanReduced = N3.frac (75762777925000000000) (8636808904568191634821) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8636808904568191634821 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8636808904568191634820 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (75762777925000000000 : Int) * 8 < (1 : Int) * 8636808904568191634821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8030706681168191634820 rfl
  have hBridge13 : q11EdgeS000G034082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G034082F04AtanIndex]
theorem q11EdgeS000G034082F04AtanRatio_exact : (q11EdgeS000G034082F04AtanReduced - (q11EdgeS000G034082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G034082F04AtanReduced * ((q11EdgeS000G034082F04AtanIndex : Rat) / 4)) = q11EdgeS000G034082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G034082F04AtanReduced = N3.frac (75762777925000000000) (8636808904568191634821) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G034082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G034082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G034082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G034082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8636808904568191634821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8636808904568191634821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((75762777925000000000 : Int) * 1 - (0 : Int) * 8636808904568191634821) * (8636808904568191634821 : Int) = (75762777925000000000 : Int) * 8636808904568191634821 * 1 := rfl
  have hBridge16 : (q11EdgeS000G034082F04AtanReduced - ((q11EdgeS000G034082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (75762777925000000000) (8636808904568191634821) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8636808904568191634821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75762777925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8636808904568191634821 * 1 := rfl
  have hBridge22 : (q11EdgeS000G034082F04AtanReduced * ((q11EdgeS000G034082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G034082F04AtanReduced * ((q11EdgeS000G034082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8636808904568191634821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8636808904568191634821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (75762777925000000000 : Int) * 1 * (8636808904568191634821 : Int) = (75762777925000000000 : Int) * 8636808904568191634821 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082F04AtanReduced - ((q11EdgeS000G034082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082F04AtanReduced * ((q11EdgeS000G034082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (75762777925000000000) (8636808904568191634821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G034082F04AtanRatio = N3.frac (75762777925000000000) (8636808904568191634821) := rfl
  have hInt35 : (8636808904568191634821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8636808904568191634821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (75762777925000000000 : Int) * 8636808904568191634821 = (75762777925000000000 : Int) * 8636808904568191634821 := rfl
  have hBridge38 : ((q11EdgeS000G034082F04AtanReduced - ((q11EdgeS000G034082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082F04AtanReduced * ((q11EdgeS000G034082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G034082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G034082F04AtanDown_exact : rdn q11EdgeS000G034082F04AtanRatio = q11EdgeS000G034082F04AtanDown := by
  have hBridge1 : q11EdgeS000G034082F04AtanRatio = N3.frac (75762777925000000000) (8636808904568191634821) := rfl
  have hInt2 : 0 < (8636808904568191634821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9645003866 : Int) * 8636808904568191634821 ≤ (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6684916266322594782014 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 < ((9645003866 : Int)+1) * 8636808904568191634821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1951892638245596852806 rfl
  have hBridge5 : (rdn q11EdgeS000G034082F04AtanRatio) = N3.frac (9645003866) 1099511627776 := root129_rdn_cert (9645003866 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082F04AtanDown = N3.frac (4822501933) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9645003866 : Int) * 549755813888 = (4822501933 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G034082F04AtanRatio) = q11EdgeS000G034082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G034082F04AtanUp_exact : rup q11EdgeS000G034082F04AtanRatio = q11EdgeS000G034082F04AtanUp := by
  have hBridge1 : q11EdgeS000G034082F04AtanRatio = N3.frac (75762777925000000000) (8636808904568191634821) := rfl
  have hInt2 : 0 < (8636808904568191634821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9645003867 : Int)-1) * 8636808904568191634821 < (75762777925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6684916266322594782013 rfl
  have hInt4 : (75762777925000000000 : Int) * 1099511627776 ≤ (9645003867 : Int) * 8636808904568191634821 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1951892638245596852807 rfl
  have hBridge5 : (rup q11EdgeS000G034082F04AtanRatio) = N3.frac (9645003867) 1099511627776 := root129_rup_cert (9645003867 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082F04AtanUp = N3.frac (9645003867) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9645003867 : Int) * 1099511627776 = (9645003867 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G034082F04AtanRatio) = q11EdgeS000G034082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G034082F04AtanH0 : Rat := ((8737564781962636893713458113782597391646029878117099416526329440501760826520611290603480006972651888520298048333330158317 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G034082F04AtanH1 : Rat := ((9636527848692966821588240774169594677508525620872320243530351625705706078378028246894189404069787 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G034082F04AtanH2 : Rat := ((19130589387649199009564559511673334098974430725242094240752057610642059037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G034082F04AtanH3 : Rat := ((9042500193351208392098189923881856992831477099055 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G034082F04AtanH4 : Rat := ((3324336695216186131813583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G034082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082F04AtanP1 : Rat := ((23256524893788736489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G034082F04AtanP2 : Rat := ((540865950135415201030513946603080047121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G034082F04AtanP3 : Rat := ((12578662433526981054186203311976240658450396316005172098169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G034082F04AtanP4 : Rat := ((292535976015885442717957086105582830650338664437254992988760842167467580388641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G034082F04AtanP5 : Rat := ((6803370208542224560635452243435803616640592613511224285880846659059028701190759560317474957821449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G034082F04AtanP6 : Rat := ((158222748616622913067667175005982636869276100191878318732354235763659376211857956797628521154326642641407469773152561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G034082F04AtanH6_exact : hsum (-q11EdgeS000G034082F04AtanDown ^ 2) 6 0 = q11EdgeS000G034082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G034082F04AtanDown = N3.frac (4822501933) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4822501933 : Int) * (4822501933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (23256524893788736489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F04AtanDown ^ 2) = (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) := pow_two q11EdgeS000G034082F04AtanDown
  have hBridge8 : (q11EdgeS000G034082F04AtanDown ^ 2) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F04AtanDown ^ 2)) = N3.frac (-23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G034082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G034082F04AtanH5_exact : hsum (-q11EdgeS000G034082F04AtanDown ^ 2) 5 1 = q11EdgeS000G034082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G034082F04AtanDown = N3.frac (4822501933) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4822501933 : Int) * (4822501933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (23256524893788736489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F04AtanDown ^ 2) = (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) := pow_two q11EdgeS000G034082F04AtanDown
  have hBridge8 : (q11EdgeS000G034082F04AtanDown ^ 2) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F04AtanDown ^ 2)) = N3.frac (-23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-23256524893788736489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH6)) = q11EdgeS000G034082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F04AtanDown ^ 2) 5 0 q11EdgeS000G034082F04AtanH6 q11EdgeS000G034082F04AtanH5 q11EdgeS000G034082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cf759ea204cb3ac6 : q11EdgeS000G034082F04AtanH4 = N3.frac (3324336695216186131813583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G034082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F04AtanH4_exact : hsum (-q11EdgeS000G034082F04AtanDown ^ 2) 4 2 = q11EdgeS000G034082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G034082F04AtanDown = N3.frac (4822501933) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4822501933 : Int) * (4822501933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (23256524893788736489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F04AtanDown ^ 2) = (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) := pow_two q11EdgeS000G034082F04AtanDown
  have hBridge8 : (q11EdgeS000G034082F04AtanDown ^ 2) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F04AtanDown ^ 2)) = N3.frac (-23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F04AtanH4 = N3.frac (3324336695216186131813583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cf759ea204cb3ac6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23256524893788736489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-23256524893788736489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH5) = N3.frac (-23256524893788736489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-23256524893788736489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324336695216186131813583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH5)) = N3.frac (3324336695216186131813583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324336695216186131813583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324336695216186131813583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH5)) = q11EdgeS000G034082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F04AtanDown ^ 2) 4 1 q11EdgeS000G034082F04AtanH5 q11EdgeS000G034082F04AtanH4 q11EdgeS000G034082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5a91afa6936d7018 : q11EdgeS000G034082F04AtanH3 = N3.frac (9042500193351208392098189923881856992831477099055) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G034082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F04AtanH3_exact : hsum (-q11EdgeS000G034082F04AtanDown ^ 2) 3 3 = q11EdgeS000G034082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G034082F04AtanDown = N3.frac (4822501933) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4822501933 : Int) * (4822501933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (23256524893788736489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F04AtanDown ^ 2) = (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) := pow_two q11EdgeS000G034082F04AtanDown
  have hBridge8 : (q11EdgeS000G034082F04AtanDown ^ 2) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F04AtanDown ^ 2)) = N3.frac (-23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F04AtanH3 = N3.frac (9042500193351208392098189923881856992831477099055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5a91afa6936d7018
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F04AtanH4 = N3.frac (3324336695216186131813583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cf759ea204cb3ac6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-23256524893788736489 : Int) * (3324336695216186131813583 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-77312519107630612444282650020598755657930087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH4) = N3.frac (-77312519107630612444282650020598755657930087) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-77312519107630612444282650020598755657930087 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042500193351208392098189923881856992831477099055 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH4)) = N3.frac (9042500193351208392098189923881856992831477099055) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042500193351208392098189923881856992831477099055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042500193351208392098189923881856992831477099055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH4)) = q11EdgeS000G034082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F04AtanDown ^ 2) 3 2 q11EdgeS000G034082F04AtanH4 q11EdgeS000G034082F04AtanH3 q11EdgeS000G034082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ad7082828b00dbda : q11EdgeS000G034082F04AtanH2 = N3.frac (19130589387649199009564559511673334098974430725242094240752057610642059037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G034082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F04AtanH2_exact : hsum (-q11EdgeS000G034082F04AtanDown ^ 2) 2 4 = q11EdgeS000G034082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G034082F04AtanDown = N3.frac (4822501933) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4822501933 : Int) * (4822501933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (23256524893788736489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F04AtanDown ^ 2) = (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) := pow_two q11EdgeS000G034082F04AtanDown
  have hBridge8 : (q11EdgeS000G034082F04AtanDown ^ 2) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F04AtanDown ^ 2)) = N3.frac (-23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F04AtanH2 = N3.frac (19130589387649199009564559511673334098974430725242094240752057610642059037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ad7082828b00dbda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F04AtanH3 = N3.frac (9042500193351208392098189923881856992831477099055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5a91afa6936d7018
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-23256524893788736489 : Int) * (9042500193351208392098189923881856992831477099055 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-210297130848761840916747711716091044008669122843458031691907545917895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH3) = N3.frac (-210297130848761840916747711716091044008669122843458031691907545917895) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-210297130848761840916747711716091044008669122843458031691907545917895 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130589387649199009564559511673334098974430725242094240752057610642059037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH3)) = N3.frac (19130589387649199009564559511673334098974430725242094240752057610642059037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130589387649199009564559511673334098974430725242094240752057610642059037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130589387649199009564559511673334098974430725242094240752057610642059037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH3)) = q11EdgeS000G034082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F04AtanDown ^ 2) 2 3 q11EdgeS000G034082F04AtanH3 q11EdgeS000G034082F04AtanH2 q11EdgeS000G034082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0b310e7104e9865b : q11EdgeS000G034082F04AtanH1 = N3.frac (9636527848692966821588240774169594677508525620872320243530351625705706078378028246894189404069787) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G034082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F04AtanH1_exact : hsum (-q11EdgeS000G034082F04AtanDown ^ 2) 1 5 = q11EdgeS000G034082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G034082F04AtanDown = N3.frac (4822501933) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4822501933 : Int) * (4822501933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (23256524893788736489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F04AtanDown ^ 2) = (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) := pow_two q11EdgeS000G034082F04AtanDown
  have hBridge8 : (q11EdgeS000G034082F04AtanDown ^ 2) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F04AtanDown ^ 2)) = N3.frac (-23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F04AtanH1 = N3.frac (9636527848692966821588240774169594677508525620872320243530351625705706078378028246894189404069787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0b310e7104e9865b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F04AtanH2 = N3.frac (19130589387649199009564559511673334098974430725242094240752057610642059037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ad7082828b00dbda
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23256524893788736489 : Int) * (19130589387649199009564559511673334098974430725242094240752057610642059037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-444911028326714217423564212564277046645173353984245879152503335949325046346109654721574101093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH2) = N3.frac (-444911028326714217423564212564277046645173353984245879152503335949325046346109654721574101093) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-444911028326714217423564212564277046645173353984245879152503335949325046346109654721574101093 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636527848692966821588240774169594677508525620872320243530351625705706078378028246894189404069787 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH2)) = N3.frac (9636527848692966821588240774169594677508525620872320243530351625705706078378028246894189404069787) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636527848692966821588240774169594677508525620872320243530351625705706078378028246894189404069787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636527848692966821588240774169594677508525620872320243530351625705706078378028246894189404069787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH2)) = q11EdgeS000G034082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F04AtanDown ^ 2) 1 4 q11EdgeS000G034082F04AtanH2 q11EdgeS000G034082F04AtanH1 q11EdgeS000G034082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_156b69b213ae3f56 : q11EdgeS000G034082F04AtanH0 = N3.frac (8737564781962636893713458113782597391646029878117099416526329440501760826520611290603480006972651888520298048333330158317) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G034082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F04AtanH0_exact : hsum (-q11EdgeS000G034082F04AtanDown ^ 2) 0 6 = q11EdgeS000G034082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G034082F04AtanDown = N3.frac (4822501933) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4822501933 : Int) * (4822501933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (23256524893788736489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082F04AtanDown ^ 2) = (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) := pow_two q11EdgeS000G034082F04AtanDown
  have hBridge8 : (q11EdgeS000G034082F04AtanDown ^ 2) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082F04AtanDown ^ 2)) = N3.frac (-23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082F04AtanH0 = N3.frac (8737564781962636893713458113782597391646029878117099416526329440501760826520611290603480006972651888520298048333330158317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_156b69b213ae3f56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082F04AtanH1 = N3.frac (9636527848692966821588240774169594677508525620872320243530351625705706078378028246894189404069787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0b310e7104e9865b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23256524893788736489 : Int) * (9636527848692966821588240774169594677508525620872320243530351625705706078378028246894189404069787 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-224112149802816401541818825250405768453102501318036557884104823770433526610134583747677710627003984979774797109357843 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH1) = N3.frac (-224112149802816401541818825250405768453102501318036557884104823770433526610134583747677710627003984979774797109357843) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-224112149802816401541818825250405768453102501318036557884104823770433526610134583747677710627003984979774797109357843 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737564781962636893713458113782597391646029878117099416526329440501760826520611290603480006972651888520298048333330158317 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH1)) = N3.frac (8737564781962636893713458113782597391646029878117099416526329440501760826520611290603480006972651888520298048333330158317) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737564781962636893713458113782597391646029878117099416526329440501760826520611290603480006972651888520298048333330158317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737564781962636893713458113782597391646029878117099416526329440501760826520611290603480006972651888520298048333330158317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082F04AtanDown ^ 2)) * q11EdgeS000G034082F04AtanH1)) = q11EdgeS000G034082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082F04AtanDown ^ 2) 0 5 q11EdgeS000G034082F04AtanH1 q11EdgeS000G034082F04AtanH0 q11EdgeS000G034082F04AtanH1_exact hBridge33
theorem q11EdgeS000G034082F04AtanP0_exact : (q11EdgeS000G034082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G034082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G034082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_126dcc0424a8c827 : q11EdgeS000G034082F04AtanP1 = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G034082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F04AtanP1_exact : (q11EdgeS000G034082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G034082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G034082F04AtanP1 = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_126dcc0424a8c827
  have hBridge2 : q11EdgeS000G034082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082F04AtanDown = N3.frac (4822501933) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4822501933 : Int) * (4822501933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (23256524893788736489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F04AtanDown ^ 2) = (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) := pow_two q11EdgeS000G034082F04AtanDown
  have hBridge10 : (q11EdgeS000G034082F04AtanDown ^ 2) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (23256524893788736489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (23256524893788736489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F04AtanP0 * (q11EdgeS000G034082F04AtanDown ^ 2)) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23256524893788736489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (23256524893788736489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F04AtanP0 * (q11EdgeS000G034082F04AtanDown ^ 2)) = q11EdgeS000G034082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F04AtanDown ^ 2) 0 q11EdgeS000G034082F04AtanP0 q11EdgeS000G034082F04AtanP1 q11EdgeS000G034082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3fd43b46144a2ca3 : q11EdgeS000G034082F04AtanP2 = N3.frac (540865950135415201030513946603080047121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G034082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F04AtanP2_exact : (q11EdgeS000G034082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G034082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G034082F04AtanP2 = N3.frac (540865950135415201030513946603080047121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3fd43b46144a2ca3
  have hBridge2 : q11EdgeS000G034082F04AtanP1 = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_126dcc0424a8c827
  have hBridge3 : q11EdgeS000G034082F04AtanDown = N3.frac (4822501933) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4822501933 : Int) * (4822501933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (23256524893788736489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F04AtanDown ^ 2) = (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) := pow_two q11EdgeS000G034082F04AtanDown
  have hBridge10 : (q11EdgeS000G034082F04AtanDown ^ 2) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23256524893788736489 : Int) * (23256524893788736489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (540865950135415201030513946603080047121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F04AtanP1 * (q11EdgeS000G034082F04AtanDown ^ 2)) = N3.frac (540865950135415201030513946603080047121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (540865950135415201030513946603080047121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (540865950135415201030513946603080047121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F04AtanP1 * (q11EdgeS000G034082F04AtanDown ^ 2)) = q11EdgeS000G034082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F04AtanDown ^ 2) 1 q11EdgeS000G034082F04AtanP1 q11EdgeS000G034082F04AtanP2 q11EdgeS000G034082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6fb9c692ddd1aeb1 : q11EdgeS000G034082F04AtanP3 = N3.frac (12578662433526981054186203311976240658450396316005172098169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G034082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F04AtanP3_exact : (q11EdgeS000G034082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G034082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G034082F04AtanP3 = N3.frac (12578662433526981054186203311976240658450396316005172098169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6fb9c692ddd1aeb1
  have hBridge2 : q11EdgeS000G034082F04AtanP2 = N3.frac (540865950135415201030513946603080047121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3fd43b46144a2ca3
  have hBridge3 : q11EdgeS000G034082F04AtanDown = N3.frac (4822501933) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4822501933 : Int) * (4822501933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (23256524893788736489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F04AtanDown ^ 2) = (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) := pow_two q11EdgeS000G034082F04AtanDown
  have hBridge10 : (q11EdgeS000G034082F04AtanDown ^ 2) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (540865950135415201030513946603080047121 : Int) * (23256524893788736489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (12578662433526981054186203311976240658450396316005172098169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F04AtanP2 * (q11EdgeS000G034082F04AtanDown ^ 2)) = N3.frac (12578662433526981054186203311976240658450396316005172098169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12578662433526981054186203311976240658450396316005172098169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (12578662433526981054186203311976240658450396316005172098169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F04AtanP2 * (q11EdgeS000G034082F04AtanDown ^ 2)) = q11EdgeS000G034082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F04AtanDown ^ 2) 2 q11EdgeS000G034082F04AtanP2 q11EdgeS000G034082F04AtanP3 q11EdgeS000G034082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0395e2790b6fe3db : q11EdgeS000G034082F04AtanP4 = N3.frac (292535976015885442717957086105582830650338664437254992988760842167467580388641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G034082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F04AtanP4_exact : (q11EdgeS000G034082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G034082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G034082F04AtanP4 = N3.frac (292535976015885442717957086105582830650338664437254992988760842167467580388641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0395e2790b6fe3db
  have hBridge2 : q11EdgeS000G034082F04AtanP3 = N3.frac (12578662433526981054186203311976240658450396316005172098169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6fb9c692ddd1aeb1
  have hBridge3 : q11EdgeS000G034082F04AtanDown = N3.frac (4822501933) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4822501933 : Int) * (4822501933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (23256524893788736489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F04AtanDown ^ 2) = (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) := pow_two q11EdgeS000G034082F04AtanDown
  have hBridge10 : (q11EdgeS000G034082F04AtanDown ^ 2) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12578662433526981054186203311976240658450396316005172098169 : Int) * (23256524893788736489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (292535976015885442717957086105582830650338664437254992988760842167467580388641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F04AtanP3 * (q11EdgeS000G034082F04AtanDown ^ 2)) = N3.frac (292535976015885442717957086105582830650338664437254992988760842167467580388641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (292535976015885442717957086105582830650338664437254992988760842167467580388641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (292535976015885442717957086105582830650338664437254992988760842167467580388641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F04AtanP3 * (q11EdgeS000G034082F04AtanDown ^ 2)) = q11EdgeS000G034082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F04AtanDown ^ 2) 3 q11EdgeS000G034082F04AtanP3 q11EdgeS000G034082F04AtanP4 q11EdgeS000G034082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ede98f5e4bbb8b12 : q11EdgeS000G034082F04AtanP5 = N3.frac (6803370208542224560635452243435803616640592613511224285880846659059028701190759560317474957821449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G034082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F04AtanP5_exact : (q11EdgeS000G034082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G034082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G034082F04AtanP5 = N3.frac (6803370208542224560635452243435803616640592613511224285880846659059028701190759560317474957821449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ede98f5e4bbb8b12
  have hBridge2 : q11EdgeS000G034082F04AtanP4 = N3.frac (292535976015885442717957086105582830650338664437254992988760842167467580388641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0395e2790b6fe3db
  have hBridge3 : q11EdgeS000G034082F04AtanDown = N3.frac (4822501933) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4822501933 : Int) * (4822501933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (23256524893788736489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F04AtanDown ^ 2) = (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) := pow_two q11EdgeS000G034082F04AtanDown
  have hBridge10 : (q11EdgeS000G034082F04AtanDown ^ 2) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (292535976015885442717957086105582830650338664437254992988760842167467580388641 : Int) * (23256524893788736489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6803370208542224560635452243435803616640592613511224285880846659059028701190759560317474957821449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F04AtanP4 * (q11EdgeS000G034082F04AtanDown ^ 2)) = N3.frac (6803370208542224560635452243435803616640592613511224285880846659059028701190759560317474957821449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6803370208542224560635452243435803616640592613511224285880846659059028701190759560317474957821449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6803370208542224560635452243435803616640592613511224285880846659059028701190759560317474957821449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F04AtanP4 * (q11EdgeS000G034082F04AtanDown ^ 2)) = q11EdgeS000G034082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F04AtanDown ^ 2) 4 q11EdgeS000G034082F04AtanP4 q11EdgeS000G034082F04AtanP5 q11EdgeS000G034082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f012068e07780f57 : q11EdgeS000G034082F04AtanP6 = N3.frac (158222748616622913067667175005982636869276100191878318732354235763659376211857956797628521154326642641407469773152561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G034082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F04AtanP6_exact : (q11EdgeS000G034082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G034082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G034082F04AtanP6 = N3.frac (158222748616622913067667175005982636869276100191878318732354235763659376211857956797628521154326642641407469773152561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f012068e07780f57
  have hBridge2 : q11EdgeS000G034082F04AtanP5 = N3.frac (6803370208542224560635452243435803616640592613511224285880846659059028701190759560317474957821449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ede98f5e4bbb8b12
  have hBridge3 : q11EdgeS000G034082F04AtanDown = N3.frac (4822501933) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4822501933 : Int) * (4822501933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (23256524893788736489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082F04AtanDown ^ 2) = (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanDown) := pow_two q11EdgeS000G034082F04AtanDown
  have hBridge10 : (q11EdgeS000G034082F04AtanDown ^ 2) = N3.frac (23256524893788736489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6803370208542224560635452243435803616640592613511224285880846659059028701190759560317474957821449 : Int) * (23256524893788736489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (158222748616622913067667175005982636869276100191878318732354235763659376211857956797628521154326642641407469773152561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082F04AtanP5 * (q11EdgeS000G034082F04AtanDown ^ 2)) = N3.frac (158222748616622913067667175005982636869276100191878318732354235763659376211857956797628521154326642641407469773152561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (158222748616622913067667175005982636869276100191878318732354235763659376211857956797628521154326642641407469773152561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (158222748616622913067667175005982636869276100191878318732354235763659376211857956797628521154326642641407469773152561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082F04AtanP5 * (q11EdgeS000G034082F04AtanDown ^ 2)) = q11EdgeS000G034082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082F04AtanDown ^ 2) 5 q11EdgeS000G034082F04AtanP5 q11EdgeS000G034082F04AtanP6 q11EdgeS000G034082F04AtanP5_exact hBridge19
def q11EdgeS000G034082F04AtanSeries : QI := ⟨((165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747 : Rat) / (45045 * 2 ^ 507)), ((165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G034082F04AtanShifted : QI := ⟨((165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747 : Rat) / (45045 * 2 ^ 507)), ((165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G034082F04AtanPositive : QI := ⟨((562305470774613719006778745008353467390571705676207582136219660508002613833713772776769371748240229458977454774225305453386197108229566155086388284576942327626432366507471 : Rat) / (859165191650390625 * 2 ^ 507)), ((562305470774941123511937626525205080158891695685106005637868667743586101308116162819089731455036964222188224697209006305171539818303109825523620691580746814268426794306097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G034082F04AtanValue : QI := ⟨((429366017423 : Rat) / 274877906944), ((858732034847 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_74ddec74686da256 : q11EdgeS000G034082F04AtanSeries.lo = N3.frac (165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d5f7e6d53f1915c : q11EdgeS000G034082F04AtanSeries.hi = N3.frac (165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F04AtanSeries_exact : atser q11EdgeS000G034082F04AtanRatio = q11EdgeS000G034082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G034082F04AtanRatio q11EdgeS000G034082F04AtanDown q11EdgeS000G034082F04AtanUp q11EdgeS000G034082F04AtanH0 q11EdgeS000G034082F04AtanP6 q11EdgeS000G034082F04AtanSeries
    q11EdgeS000G034082F04AtanDown_exact q11EdgeS000G034082F04AtanUp_exact q11EdgeS000G034082F04AtanH0_exact q11EdgeS000G034082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F04AtanDown = N3.frac (4822501933) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G034082F04AtanUp = N3.frac (9645003867) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082F04AtanH0 = N3.frac (8737564781962636893713458113782597391646029878117099416526329440501760826520611290603480006972651888520298048333330158317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_156b69b213ae3f56
  have hBridge7 : q11EdgeS000G034082F04AtanP6 = N3.frac (158222748616622913067667175005982636869276100191878318732354235763659376211857956797628521154326642641407469773152561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f012068e07780f57
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (4822501933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4822501933 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G034082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4822501933 : Int) * (8737564781962636893713458113782597391646029878117099416526329440501760826520611290603480006972651888520298048333330158317 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (42136923050727539953710267301831109862973737138995466336551395872214550075799325613276907070152467210525237847823612116810928526761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanH0) = N3.frac (42136923050727539953710267301831109862973737138995466336551395872214550075799325613276907070152467210525237847823612116810928526761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4822501933 : Int) * (158222748616622913067667175005982636869276100191878318732354235763659376211857956797628521154326642641407469773152561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (763029511048237074200915911267000552866521061486034862987568411610985072935259214177994033082671625451587748821667296926400413 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanP6) = N3.frac (763029511048237074200915911267000552866521061486034862987568411610985072935259214177994033082671625451587748821667296926400413) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (763029511048237074200915911267000552866521061486034862987568411610985072935259214177994033082671625451587748821667296926400413 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (763029511048237074200915911267000552866521061486034862987568411610985072935259214177994033082671625451587748821667296926400413 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanP6) / (13 : Rat)) = N3.frac (763029511048237074200915911267000552866521061486034862987568411610985072935259214177994033082671625451587748821667296926400413) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((42136923050727539953710267301831109862973737138995466336551395872214550075799325613276907070152467210525237847823612116810928526761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (763029511048237074200915911267000552866521061486034862987568411610985072935259214177994033082671625451587748821667296926400413 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanH0) - ((q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanP6) / (13 : Rat))) = N3.frac (165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((42136923050727539953710267301831109862973737138995466336551395872214550075799325613276907070152467210525237847823612116810928526761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (763029511048237074200915911267000552866521061486034862987568411610985072935259214177994033082671625451587748821667296926400413 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (165556346264202894077092338547748724541692234441831001229409532327980231394734948825942814999931457339849513363364086101101615381486700809944913763343352837 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanH0) + ((q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanP6) / (13 : Rat))) = N3.frac (165556346264202894077092338547748724541692234441831001229409532327980231394734948825942814999931457339849513363364086101101615381486700809944913763343352837) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9645003867 : Int) * 549755813888 - (4822501933 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G034082F04AtanUp - q11EdgeS000G034082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((165556346264202894077092338547748724541692234441831001229409532327980231394734948825942814999931457339849513363364086101101615381486700809944913763343352837 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanH0) + ((q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G034082F04AtanUp - q11EdgeS000G034082F04AtanDown)) = N3.frac (165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G034082F04AtanSeries.lo = N3.frac (165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74ddec74686da256
  have hBridge52 : q11EdgeS000G034082F04AtanSeries.hi = N3.frac (165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d5f7e6d53f1915c
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanH0) - ((q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanP6) / (13 : Rat))) = q11EdgeS000G034082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanH0) + ((q11EdgeS000G034082F04AtanDown * q11EdgeS000G034082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G034082F04AtanUp - q11EdgeS000G034082F04AtanDown)) = q11EdgeS000G034082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d4b2cc29be1244b4 : q11EdgeS000G034082F04AtanShifted.lo = N3.frac (165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0a82e0cc6624e4f : q11EdgeS000G034082F04AtanShifted.hi = N3.frac (165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F04AtanShifted_exact : atanS q11EdgeS000G034082F04AtanReduced = q11EdgeS000G034082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G034082F04AtanReduced q11EdgeS000G034082F04AtanRatio q11EdgeS000G034082F04AtanIndex q11EdgeS000G034082F04AtanSeries q11EdgeS000G034082F04AtanShifted
    q11EdgeS000G034082F04AtanIndex_exact q11EdgeS000G034082F04AtanRatio_exact q11EdgeS000G034082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F04AtanSeries.lo = N3.frac (165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74ddec74686da256
  have hBridge5 : q11EdgeS000G034082F04AtanSeries.hi = N3.frac (165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d5f7e6d53f1915c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G034082F04AtanSeries.lo) = N3.frac (165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G034082F04AtanSeries.hi) = N3.frac (165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G034082F04AtanShifted.lo = N3.frac (165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4b2cc29be1244b4
  have hBridge17 : q11EdgeS000G034082F04AtanShifted.hi = N3.frac (165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0a82e0cc6624e4f
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G034082F04AtanSeries.lo) = q11EdgeS000G034082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G034082F04AtanSeries.hi) = q11EdgeS000G034082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G034082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_61e50cf0a23df8c0 : q11EdgeS000G034082F04AtanPositive.lo = N3.frac (562305470774613719006778745008353467390571705676207582136219660508002613833713772776769371748240229458977454774225305453386197108229566155086388284576942327626432366507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_758e65aba768e6a8 : q11EdgeS000G034082F04AtanPositive.hi = N3.frac (562305470774941123511937626525205080158891695685106005637868667743586101308116162819089731455036964222188224697209006305171539818303109825523620691580746814268426794306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G034082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082F04AtanPositive_exact : atanP q11EdgeS000G034082F04AtanMagnitude = q11EdgeS000G034082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G034082F04AtanMagnitude q11EdgeS000G034082F04AtanReduced q11EdgeS000G034082F04AtanShifted q11EdgeS000G034082F04AtanPositive
    q11EdgeS000G034082F04AtanReduced_exact q11EdgeS000G034082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F04AtanMagnitude = N3.frac (8636808904568191634821) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (1 : Int) * 75762777925000000000 < (8636808904568191634821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8561046126643191634820 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G034082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G034082F04AtanShifted.lo = N3.frac (165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4b2cc29be1244b4
  have hBridge24 : q11EdgeS000G034082F04AtanShifted.hi = N3.frac (165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0a82e0cc6624e4f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (165556346281368319302798377373747753742868159276113911792928041298982517191405465180329575541718467644109156410348266290599144840510804089299594038199534597 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562305470774613719006778745008353467390571705676207582136219660508002613833713772776769371748240229458977454774225305453386197108229566155086388284576942327626432366507471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082F04AtanShifted.hi) = N3.frac (562305470774613719006778745008353467390571705676207582136219660508002613833713772776769371748240229458977454774225305453386197108229566155086388284576942327626432366507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (165556346264202894077092333259954212977409310229483736149095700962989275296513348322093722535804901898503159109865436838187251001983601475790546063388490747 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562305470774941123511937626525205080158891695685106005637868667743586101308116162819089731455036964222188224697209006305171539818303109825523620691580746814268426794306097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082F04AtanShifted.lo) = N3.frac (562305470774941123511937626525205080158891695685106005637868667743586101308116162819089731455036964222188224697209006305171539818303109825523620691580746814268426794306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G034082F04AtanPositive.lo = N3.frac (562305470774613719006778745008353467390571705676207582136219660508002613833713772776769371748240229458977454774225305453386197108229566155086388284576942327626432366507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_61e50cf0a23df8c0
  have hBridge46 : q11EdgeS000G034082F04AtanPositive.hi = N3.frac (562305470774941123511937626525205080158891695685106005637868667743586101308116162819089731455036964222188224697209006305171539818303109825523620691580746814268426794306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_758e65aba768e6a8
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (562305470774613719006778745008353467390571705676207582136219660508002613833713772776769371748240229458977454774225305453386197108229566155086388284576942327626432366507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562305470774613719006778745008353467390571705676207582136219660508002613833713772776769371748240229458977454774225305453386197108229566155086388284576942327626432366507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082F04AtanShifted.hi) = q11EdgeS000G034082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (562305470774941123511937626525205080158891695685106005637868667743586101308116162819089731455036964222188224697209006305171539818303109825523620691580746814268426794306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562305470774941123511937626525205080158891695685106005637868667743586101308116162819089731455036964222188224697209006305171539818303109825523620691580746814268426794306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082F04AtanShifted.lo) = q11EdgeS000G034082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G034082F04AtanValue_exact : atanI q11EdgeS000G034082F04AtanArgument = q11EdgeS000G034082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G034082F04AtanArgument q11EdgeS000G034082F04AtanMagnitude q11EdgeS000G034082F04AtanPositive q11EdgeS000G034082F04AtanValue
    q11EdgeS000G034082F04AtanMagnitude_exact q11EdgeS000G034082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F04AtanArgument = N3.frac (8636808904568191634821) (75762777925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75762777925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75762777924999999999 rfl
  have hInt7 : (0 : Int) * 75762777925000000000 ≤ (8636808904568191634821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8636808904568191634821 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G034082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082F04AtanPositive.lo = N3.frac (562305470774613719006778745008353467390571705676207582136219660508002613833713772776769371748240229458977454774225305453386197108229566155086388284576942327626432366507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_61e50cf0a23df8c0
  have hBridge10 : q11EdgeS000G034082F04AtanPositive.hi = N3.frac (562305470774941123511937626525205080158891695685106005637868667743586101308116162819089731455036964222188224697209006305171539818303109825523620691580746814268426794306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_758e65aba768e6a8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1717464069692 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (562305470774613719006778745008353467390571705676207582136219660508002613833713772776769371748240229458977454774225305453386197108229566155086388284576942327626432366507471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 278012203405083500634924398671562458254993747042083405986193704912338510872775105683529541881029574687100623216677813045877636749185118335525212371774545742201263275114496 rfl
  have hInt13 : (562305470774613719006778745008353467390571705676207582136219660508002613833713772776769371748240229458977454774225305453386197108229566155086388284576942327626432366507471 : Int) * 1099511627776 < ((1717464069692 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 81972855024315206725290762201482472925666997498956275269360151718253156263573930753767580454957614665589051310973415954635525655867146142226700531700654257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G034082F04AtanPositive.lo) = N3.frac (1717464069692) 1099511627776 := root129_rdn_cert (1717464069692 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1717464069694 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (562305470774941123511937626525205080158891695685106005637868667743586101308116162819089731455036964222188224697209006305171539818303109825523620691580746814268426794306097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 278012205384122399371745967344855306598295351439357490541442070408825851992938298532152349804641943528442026952166462936341708099195947318944913600890687210190240871350271 rfl
  have hInt17 : (562305470774941123511937626525205080158891695685106005637868667743586101308116162819089731455036964222188224697209006305171539818303109825523620691580746814268426794306097 : Int) * 1099511627776 ≤ (1717464069694 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 81972853045276307988469193528189624582365393101682190714111786221765815143410737905144772531345245824247647575484766064171454305856317158806999302584512789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G034082F04AtanPositive.hi) = N3.frac (1717464069694) 1099511627776 := root129_rup_cert (1717464069694 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G034082F04AtanValue.lo = N3.frac (429366017423) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G034082F04AtanValue.hi = N3.frac (858732034847) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717464069692 : Int) * 274877906944 = (429366017423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G034082F04AtanPositive.lo) = q11EdgeS000G034082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717464069694 : Int) * 549755813888 = (858732034847 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G034082F04AtanPositive.hi) = q11EdgeS000G034082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G034082F04 : EV := ⟨⟨((3590608161067 : Rat) / 549755813888), ((7181216322359 : Rat) / 1099511627776)⟩, ⟨((4249013914667 : Rat) / 2199023255552), ((1062253478683 : Rat) / 549755813888)⟩, ⟨((429366017423 : Rat) / 274877906944), ((858732034847 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G034082F04AtU_exact : edge q11EdgeS000G034082F04U q11EdgeS000G034082Y = q11EdgeS000G034082F04 := by
  refine q11Edge082_exact q11EdgeS000G034082F04U q11EdgeS000G034082Y q11EdgeS000G034082F04LogArgument q11EdgeS000G034082F04AtanArgument q11EdgeS000G034082F04LogValue q11EdgeS000G034082F04AtanValue q11EdgeS000G034082F04
    q11EdgeS000G034082F04LogArgument_exact q11EdgeS000G034082F04AtanArgument_exact q11EdgeS000G034082F04LogValue_exact q11EdgeS000G034082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082F04U = N3.frac (8636808904568191634821) (1250875650505354645000) := rfl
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
  have hInt18 : (0 : Int) * 1250875650505354645000 ≤ (8636808904568191634821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8636808904568191634821 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G034082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250175130101070929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250175130101070928 rfl
  have hInt22 : (0 : Int) * 250175130101070929 ≤ (15152555585000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15152555585000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G034082F04LogValue.lo = N3.frac (4249013914667) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G034082F04LogValue.hi = N3.frac (1062253478683) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249013914667 : Int) * (2199023255552 : Int) = (4249013914667 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F04LogValue.lo) = N3.frac (4249013914667) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1062253478683 : Int) * (549755813888 : Int) = (1062253478683 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F04LogValue.hi) = N3.frac (1062253478683) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G034082F04AtanValue.lo = N3.frac (429366017423) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G034082F04AtanValue.hi = N3.frac (858732034847) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249013914667 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049990659115 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F04LogValue.lo) - (1 : Rat)) = N3.frac (2049990659115) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (550140929053002145091245047808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8636808904568191634821 : Int) * (2049990659115 : Int) * (550140929053002145091245047808000 : Int) = (3541075515785209660786066235008683 : Int) * 1250875650505354645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F04LogValue.lo) - (1 : Rat))) = N3.frac (3541075515785209660786066235008683) (550140929053002145091245047808000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074494002056644814631337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15152555585000000 : Int) * (429366017423 : Int) * (1074494002056644814631337984 : Int) = (101656131958001343085234375 : Int) * 250175130101070929 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G034082Y * q11EdgeS000G034082F04AtanValue.lo) = N3.frac (101656131958001343085234375) (1074494002056644814631337984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (550140929053002145091245047808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074494002056644814631337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (550140929053002145091245047808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3541075515785209660786066235008683 : Int) * 1074494002056644814631337984 + (101656131958001343085234375 : Int) * 550140929053002145091245047808000) * (550140929053002145091245047808000 : Int) = (3593123455347706348445706235008683 : Int) * 550140929053002145091245047808000 * 1074494002056644814631337984 := rfl
  have hBridge57 : ((q11EdgeS000G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F04AtanValue.lo)) = N3.frac (3593123455347706348445706235008683) (550140929053002145091245047808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1062253478683 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (512497664795 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F04LogValue.hi) - (1 : Rat)) = N3.frac (512497664795) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137535232263250536272811261952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8636808904568191634821 : Int) * (512497664795 : Int) * (137535232263250536272811261952000 : Int) = (885268878974372044136363181565339 : Int) * 1250875650505354645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F04LogValue.hi) - (1 : Rat))) = N3.frac (885268878974372044136363181565339) (137535232263250536272811261952000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15152555585000000 : Int) * (858732034847 : Int) * (2148988004113289629262675968 : Int) = (203312263916239444851484375 : Int) * 250175130101070929 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G034082Y * q11EdgeS000G034082F04AtanValue.hi) = N3.frac (203312263916239444851484375) (2148988004113289629262675968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137535232263250536272811261952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137535232263250536272811261952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((885268878974372044136363181565339 : Int) * 2148988004113289629262675968 + (203312263916239444851484375 : Int) * 137535232263250536272811261952000) * (137535232263250536272811261952000 : Int) = (898280863865011368606858181565339 : Int) * 137535232263250536272811261952000 * 2148988004113289629262675968 := rfl
  have hBridge77 : ((q11EdgeS000G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F04AtanValue.hi)) = N3.frac (898280863865011368606858181565339) (137535232263250536272811261952000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (550140929053002145091245047808000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7181216322134 : Int) * 550140929053002145091245047808000 ≤ (3593123455347706348445706235008683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100367324224105949602684241707008 rfl
  have hInt80 : (3593123455347706348445706235008683 : Int) * 1099511627776 < ((7181216322134 : Int)+1) * 550140929053002145091245047808000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449773604828896195488560806100991 rfl
  have hBridge81 : (rdn ((q11EdgeS000G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F04AtanValue.lo))) = N3.frac (7181216322134) 1099511627776 := root129_rdn_cert (7181216322134 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137535232263250536272811261952000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7181216322359 : Int)-1) * 137535232263250536272811261952000 < (898280863865011368606858181565339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96743621863213469302827268440063 rfl
  have hInt84 : (898280863865011368606858181565339 : Int) * 1099511627776 ≤ (7181216322359 : Int) * 137535232263250536272811261952000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40791610400037066969983993511936 rfl
  have hBridge85 : (rup ((q11EdgeS000G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F04AtanValue.hi))) = N3.frac (7181216322359) 1099511627776 := root129_rup_cert (7181216322359 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G034082F04.g.lo = N3.frac (3590608161067) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7181216322134 : Int) * 549755813888 = (3590608161067 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F04AtanValue.lo))) = q11EdgeS000G034082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G034082F04.g.hi = N3.frac (7181216322359) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7181216322359 : Int) * 1099511627776 = (7181216322359 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082F04AtanValue.hi))) = q11EdgeS000G034082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G034082F04.l.lo = N3.frac (4249013914667) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249013914667 : Int) * 2199023255552 = (4249013914667 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F04LogValue.lo) = q11EdgeS000G034082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G034082F04.l.hi = N3.frac (1062253478683) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1062253478683 : Int) * 549755813888 = (1062253478683 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082F04LogValue.hi) = q11EdgeS000G034082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G034082F04.a.lo = N3.frac (429366017423) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (429366017423 : Int) * 274877906944 = (429366017423 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G034082F04AtanValue.lo = q11EdgeS000G034082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G034082F04.a.hi = N3.frac (858732034847) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (858732034847 : Int) * 549755813888 = (858732034847 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G034082F04AtanValue.hi = q11EdgeS000G034082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G034082F04_exact : edge (q11EdgeS000G034082X + frequencyEdge 4) q11EdgeS000G034082Y = q11EdgeS000G034082F04 := by
  rw [q11EdgeS000G034082F04U_exact]
  exact q11EdgeS000G034082F04AtU_exact

end Li2Lean.P0.Q11Data
end
