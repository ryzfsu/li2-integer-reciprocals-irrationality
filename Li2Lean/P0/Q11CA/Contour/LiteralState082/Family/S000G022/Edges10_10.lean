/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G022.Coordinates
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
def q11EdgeS000G022082F01U : Rat := ((19534010344724783114741 : Rat) / 5001489364887230045000)
def q11EdgeS000G022082F01LogArgument : Rat := ((381616612039840455452462276325221665571497081 : Rat) / 25014895867080067763764659912750702025000000)
def q11EdgeS000G022082F01AtanArgument : Rat := ((19534010344724783114741 : Rat) / 197615515650000000000)
theorem q11EdgeS000G022082F01U_exact : q11EdgeS000G022082X + frequencyEdge 1 = q11EdgeS000G022082F01U := by
  have hBridge1 : q11EdgeS000G022082X = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031776297393938047241 : Int) * 2 + (3 : Int) * 5001489364887230045000) * (5001489364887230045000 : Int) = (19534010344724783114741 : Int) * 5001489364887230045000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G022082X + frequencyEdge 1) = N3.frac (19534010344724783114741) (5001489364887230045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G022082F01U = N3.frac (19534010344724783114741) (5001489364887230045000) := rfl
  have hInt9 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19534010344724783114741 : Int) * 5001489364887230045000 = (19534010344724783114741 : Int) * 5001489364887230045000 := rfl
  have hBridge12 : (q11EdgeS000G022082X + frequencyEdge 1) = q11EdgeS000G022082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G022082F01LogArgument_exact : q11EdgeS000G022082F01U ^ 2 + q11EdgeS000G022082Y ^ 2 = q11EdgeS000G022082F01LogArgument := by
  have hBridge1 : q11EdgeS000G022082F01U = N3.frac (19534010344724783114741) (5001489364887230045000) := rfl
  have hInt2 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19534010344724783114741 : Int) * (19534010344724783114741 : Int) * (25014895867080067763764659912750702025000000 : Int) = (381577560147814840057539776325221665571497081 : Int) * 5001489364887230045000 * 5001489364887230045000 := rfl
  have hBridge6 : (q11EdgeS000G022082F01U * q11EdgeS000G022082F01U) = N3.frac (381577560147814840057539776325221665571497081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F01U ^ 2) = (q11EdgeS000G022082F01U * q11EdgeS000G022082F01U) := pow_two q11EdgeS000G022082F01U
  have hBridge8 : (q11EdgeS000G022082F01U ^ 2) = N3.frac (381577560147814840057539776325221665571497081) (25014895867080067763764659912750702025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt10 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000595834683202710550586396510028081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39523103130000000 : Int) * (39523103130000000 : Int) * (1000595834683202710550586396510028081 : Int) = (1562075681024615796900000000000000 : Int) * 1000297872977446009 * 1000297872977446009 := rfl
  have hBridge14 : (q11EdgeS000G022082Y * q11EdgeS000G022082Y) = N3.frac (1562075681024615796900000000000000) (1000595834683202710550586396510028081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G022082Y ^ 2) = (q11EdgeS000G022082Y * q11EdgeS000G022082Y) := pow_two q11EdgeS000G022082Y
  have hBridge16 : (q11EdgeS000G022082Y ^ 2) = N3.frac (1562075681024615796900000000000000) (1000595834683202710550586396510028081) := hBridge15.trans hBridge14
  have hInt17 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000595834683202710550586396510028081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((381577560147814840057539776325221665571497081 : Int) * 1000595834683202710550586396510028081 + (1562075681024615796900000000000000 : Int) * 25014895867080067763764659912750702025000000) * (25014895867080067763764659912750702025000000 : Int) = (381616612039840455452462276325221665571497081 : Int) * 25014895867080067763764659912750702025000000 * 1000595834683202710550586396510028081 := rfl
  have hBridge21 : ((q11EdgeS000G022082F01U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = N3.frac (381616612039840455452462276325221665571497081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G022082F01LogArgument = N3.frac (381616612039840455452462276325221665571497081) (25014895867080067763764659912750702025000000) := rfl
  have hInt23 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381616612039840455452462276325221665571497081 : Int) * 25014895867080067763764659912750702025000000 = (381616612039840455452462276325221665571497081 : Int) * 25014895867080067763764659912750702025000000 := rfl
  have hBridge26 : ((q11EdgeS000G022082F01U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = q11EdgeS000G022082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G022082F01AtanArgument_exact : q11EdgeS000G022082F01U / q11EdgeS000G022082Y = q11EdgeS000G022082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G022082F01U = N3.frac (19534010344724783114741) (5001489364887230045000) := rfl
  have hBridge2 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (39523103130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19534010344724783114741 : Int) * 1000297872977446009 * (197615515650000000000 : Int) = (19534010344724783114741 : Int) * 5001489364887230045000 * (39523103130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G022082F01U / q11EdgeS000G022082Y) = N3.frac (19534010344724783114741) (197615515650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G022082F01AtanArgument = N3.frac (19534010344724783114741) (197615515650000000000) := rfl
  have hInt10 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19534010344724783114741 : Int) * 197615515650000000000 = (19534010344724783114741 : Int) * 197615515650000000000 := rfl
  have hBridge13 : (q11EdgeS000G022082F01U / q11EdgeS000G022082Y) = q11EdgeS000G022082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G022082F01LogK : Int := 4
def q11EdgeS000G022082F01LogDown : Rat := ((1048355109391 : Rat) / 1099511627776)
def q11EdgeS000G022082F01LogUp : Rat := ((65522194337 : Rat) / 68719476736)
def q11EdgeS000G022082F01LogY : Rat := ((-51156518385 : Rat) / 2147866737167)
theorem q11EdgeS000G022082F01LogK_exact : logRed q11EdgeS000G022082F01LogArgument = q11EdgeS000G022082F01LogK := by
  have hBridge1 : q11EdgeS000G022082F01LogArgument = N3.frac (381616612039840455452462276325221665571497081) (25014895867080067763764659912750702025000000) := rfl
  have hInt2 : (25014895867080067763764659912750702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7873133634420960034008432282195229893277321 : Int) * 381616612039840455452462276325221665571497081 + (-120109178134082444249669928608223969201931899 : Int) * 25014895867080067763764659912750702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G022082F01LogArgument.num = (381616612039840455452462276325221665571497081 : Int) ∧ q11EdgeS000G022082F01LogArgument.den = (25014895867080067763764659912750702025000000 : Nat) := N3.canonical hInt2 (7873133634420960034008432282195229893277321) (-120109178134082444249669928608223969201931899) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 381616612039840455452462276325221665571497081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (381616612039840455452462276325221665571497081 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 381616612039840455452462276325221665571497081 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25014895867080067763764659912750702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25014895867080067763764659912750702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25014895867080067763764659912750702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400238333873281084220234558604011232400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381616612039840455452462276325221665571497081 : Int) * 1 * (400238333873281084220234558604011232400000000 : Int) = (381616612039840455452462276325221665571497081 : Int) * 25014895867080067763764659912750702025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G022082F01LogArgument / pow2z (4 : Int)) = N3.frac (381616612039840455452462276325221665571497081) (400238333873281084220234558604011232400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400238333873281084220234558604011232400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400238333873281084220234558604011232399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (381616612039840455452462276325221665571497081 : Int) * 3 ≤ (4 : Int) * 400238333873281084220234558604011232400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 456103499373602970523551405440379932885508757 rfl
  have hBridge42 : (q11EdgeS000G022082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (400238333873281084220234558604011232400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400238333873281084220234558604011232399999999 rfl
  have hInt45 : (2 : Int) * 400238333873281084220234558604011232400000000 ≤ (381616612039840455452462276325221665571497081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344373168372959197916917711767642531914491243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G022082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G022082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G022082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 381616612039840455452462276325221665571497081 : Int) - (Nat.log2 25014895867080067763764659912750702025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G022082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G022082F01LogDown_exact : rdn (q11EdgeS000G022082F01LogArgument / pow2z q11EdgeS000G022082F01LogK) = q11EdgeS000G022082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G022082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G022082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F01LogArgument = N3.frac (381616612039840455452462276325221665571497081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400238333873281084220234558604011232400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381616612039840455452462276325221665571497081 : Int) * 1 * (400238333873281084220234558604011232400000000 : Int) = (381616612039840455452462276325221665571497081 : Int) * 25014895867080067763764659912750702025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F01LogArgument / pow2z q11EdgeS000G022082F01LogK) = N3.frac (381616612039840455452462276325221665571497081) (400238333873281084220234558604011232400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400238333873281084220234558604011232400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048355109391 : Int) * 400238333873281084220234558604011232400000000 ≤ (381616612039840455452462276325221665571497081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92087158078927408591985282443929371142521856 rfl
  have hInt18 : (381616612039840455452462276325221665571497081 : Int) * 1099511627776 < ((1048355109391 : Int)+1) * 400238333873281084220234558604011232400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308151175794353675628249276160081861257478143 rfl
  have hBridge19 : (rdn (q11EdgeS000G022082F01LogArgument / pow2z q11EdgeS000G022082F01LogK)) = N3.frac (1048355109391) 1099511627776 := root129_rdn_cert (1048355109391 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082F01LogDown = N3.frac (1048355109391) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048355109391 : Int) * 1099511627776 = (1048355109391 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G022082F01LogArgument / pow2z q11EdgeS000G022082F01LogK)) = q11EdgeS000G022082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082F01LogUp_exact : rup (q11EdgeS000G022082F01LogArgument / pow2z q11EdgeS000G022082F01LogK) = q11EdgeS000G022082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G022082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G022082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F01LogArgument = N3.frac (381616612039840455452462276325221665571497081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400238333873281084220234558604011232400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381616612039840455452462276325221665571497081 : Int) * 1 * (400238333873281084220234558604011232400000000 : Int) = (381616612039840455452462276325221665571497081 : Int) * 25014895867080067763764659912750702025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F01LogArgument / pow2z q11EdgeS000G022082F01LogK) = N3.frac (381616612039840455452462276325221665571497081) (400238333873281084220234558604011232400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400238333873281084220234558604011232400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048355109392 : Int)-1) * 400238333873281084220234558604011232400000000 < (381616612039840455452462276325221665571497081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92087158078927408591985282443929371142521855 rfl
  have hInt18 : (381616612039840455452462276325221665571497081 : Int) * 1099511627776 ≤ (1048355109392 : Int) * 400238333873281084220234558604011232400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 308151175794353675628249276160081861257478144 rfl
  have hBridge19 : (rup (q11EdgeS000G022082F01LogArgument / pow2z q11EdgeS000G022082F01LogK)) = N3.frac (1048355109392) 1099511627776 := root129_rup_cert (1048355109392 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082F01LogUp = N3.frac (65522194337) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048355109392 : Int) * 68719476736 = (65522194337 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G022082F01LogArgument / pow2z q11EdgeS000G022082F01LogK)) = q11EdgeS000G022082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082F01LogY_exact : logCoordinate q11EdgeS000G022082F01LogDown = q11EdgeS000G022082F01LogY := by
  have hBridge1 : q11EdgeS000G022082F01LogDown = N3.frac (1048355109391) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048355109391 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-51156518385 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G022082F01LogDown - (1 : Rat)) = N3.frac (-51156518385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048355109391 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2147866737167 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G022082F01LogDown + (1 : Rat)) = N3.frac (2147866737167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51156518385 : Int) * 1099511627776 * (2147866737167 : Int) = (-51156518385 : Int) * 1099511627776 * (2147866737167 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G022082F01LogDown - (1 : Rat)) / (q11EdgeS000G022082F01LogDown + (1 : Rat))) = N3.frac (-51156518385) (2147866737167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G022082F01LogDown = ((q11EdgeS000G022082F01LogDown - (1 : Rat)) / (q11EdgeS000G022082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G022082F01LogDown = N3.frac (-51156518385) (2147866737167) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G022082F01LogY = N3.frac (-51156518385) (2147866737167) := rfl
  have hInt23 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51156518385 : Int) * 2147866737167 = (-51156518385 : Int) * 2147866737167 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G022082F01LogDown = q11EdgeS000G022082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G022082F01LogH0 : Rat := ((22990485862229941673944979905314971053707391618098637509903887399993889735394690036327062269704983503782250860191094204245764 : Rat) / 22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939)
def q11EdgeS000G022082F01LogH1 : Rat := ((4984242860016530834171627794923084102538372289812238061557289882882285600748634510861646023632416491 : Rat) / 14947638938963143346844054169607943338763381727532331540883310803731234929016402575540983474073320353)
def q11EdgeS000G022082F01LogH2 : Rat := ((1080469951554397247285892369702897077800129869591686420947237243632015361184 : Rat) / 5400160698085931639290338086709073317877575772983595939005721430446251270295)
def q11EdgeS000G022082F01LogH3 : Rat := ((234214444412615884352902533822558810426848501050231 : Rat) / 1638777734380223414677664850248615331011875767464717)
def q11EdgeS000G022082F01LogH4 : Rat := ((50770199631272034838118804 : Rat) / 456719820542213051259403011)
def q11EdgeS000G022082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082F01LogP1 : Rat := ((2616989373274843008225 : Rat) / 4613331520628414659185889)
def q11EdgeS000G022082F01LogP2 : Rat := ((6848633379833455592611891865020167417650625 : Rat) / 21282827719223680710099543509722277026128256720321)
def q11EdgeS000G022082F01LogP3 : Rat := ((17922800776479524796076314308753331007763086715168352737051390625 : Rat) / 98184739965198757078006147031074060325046832236065380709194935099022750369)
def q11EdgeS000G022082F01LogP4 : Rat := ((46903779171369021224646705063087402026955755378935834599687356424065944740794562890625 : Rat) / 452958755726155858995274368775998282992829749319161561844948812234279846333830381076999499214343041)
def q11EdgeS000G022082F01LogP5 : Rat := ((122746691657902650170892032414520799607095151347051149543591470464872970521952673699282381869708326650390625 : Rat) / 2089648905336101234840491358176963509935283182056712724422442232590855381875071826857997802193236075887926829928493032548449)
def q11EdgeS000G022082F01LogP6 : Rat := ((321226787673375056950685559726340239979721693210905922693047877383520949163909336690703812319747170310498788423752422246337890625 : Rat) / 9640243162033698025265513038211184316958762547739712901982090447798794676136849996601403383705632076805703086150304375113341472733867120641289636161)
theorem q11EdgeS000G022082F01LogH6_exact : hsum (q11EdgeS000G022082F01LogY ^ 2) 6 0 = q11EdgeS000G022082F01LogH6 := by
  have hBridge1 : q11EdgeS000G022082F01LogY = N3.frac (-51156518385) (2147866737167) := rfl
  have hInt2 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51156518385 : Int) * (-51156518385 : Int) * (4613331520628414659185889 : Int) = (2616989373274843008225 : Int) * 2147866737167 * 2147866737167 := rfl
  have hBridge6 : (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) = N3.frac (2616989373274843008225) (4613331520628414659185889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F01LogY ^ 2) = (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) := pow_two q11EdgeS000G022082F01LogY
  have hBridge8 : (q11EdgeS000G022082F01LogY ^ 2) = N3.frac (2616989373274843008225) (4613331520628414659185889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G022082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G022082F01LogH5_exact : hsum (q11EdgeS000G022082F01LogY ^ 2) 5 1 = q11EdgeS000G022082F01LogH5 := by
  have hBridge1 : q11EdgeS000G022082F01LogY = N3.frac (-51156518385) (2147866737167) := rfl
  have hInt2 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51156518385 : Int) * (-51156518385 : Int) * (4613331520628414659185889 : Int) = (2616989373274843008225 : Int) * 2147866737167 * 2147866737167 := rfl
  have hBridge6 : (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) = N3.frac (2616989373274843008225) (4613331520628414659185889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F01LogY ^ 2) = (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) := pow_two q11EdgeS000G022082F01LogY
  have hBridge8 : (q11EdgeS000G022082F01LogY ^ 2) = N3.frac (2616989373274843008225) (4613331520628414659185889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2616989373274843008225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4613331520628414659185889 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH6)) = q11EdgeS000G022082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F01LogY ^ 2) 5 0 q11EdgeS000G022082F01LogH6 q11EdgeS000G022082F01LogH5 q11EdgeS000G022082F01LogH6_exact hBridge32
theorem q11EdgeS000G022082F01LogH4_exact : hsum (q11EdgeS000G022082F01LogY ^ 2) 4 2 = q11EdgeS000G022082F01LogH4 := by
  have hBridge1 : q11EdgeS000G022082F01LogY = N3.frac (-51156518385) (2147866737167) := rfl
  have hInt2 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51156518385 : Int) * (-51156518385 : Int) * (4613331520628414659185889 : Int) = (2616989373274843008225 : Int) * 2147866737167 * 2147866737167 := rfl
  have hBridge6 : (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) = N3.frac (2616989373274843008225) (4613331520628414659185889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F01LogY ^ 2) = (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) := pow_two q11EdgeS000G022082F01LogY
  have hBridge8 : (q11EdgeS000G022082F01LogY ^ 2) = N3.frac (2616989373274843008225) (4613331520628414659185889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F01LogH4 = N3.frac (50770199631272034838118804) (456719820542213051259403011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50746646726912561251044779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2616989373274843008225 : Int) * (1 : Int) * (50746646726912561251044779 : Int) = (2616989373274843008225 : Int) * 4613331520628414659185889 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH5) = N3.frac (2616989373274843008225) (50746646726912561251044779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50746646726912561251044779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456719820542213051259403011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50746646726912561251044779 + (2616989373274843008225 : Int) * 9) * (456719820542213051259403011 : Int) = (50770199631272034838118804 : Int) * 9 * 50746646726912561251044779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH5)) = N3.frac (50770199631272034838118804) (456719820542213051259403011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456719820542213051259403011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456719820542213051259403011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50770199631272034838118804 : Int) * 456719820542213051259403011 = (50770199631272034838118804 : Int) * 456719820542213051259403011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH5)) = q11EdgeS000G022082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F01LogY ^ 2) 4 1 q11EdgeS000G022082F01LogH5 q11EdgeS000G022082F01LogH4 q11EdgeS000G022082F01LogH5_exact hBridge32
theorem q11EdgeS000G022082F01LogH3_exact : hsum (q11EdgeS000G022082F01LogY ^ 2) 3 3 = q11EdgeS000G022082F01LogH3 := by
  have hBridge1 : q11EdgeS000G022082F01LogY = N3.frac (-51156518385) (2147866737167) := rfl
  have hInt2 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51156518385 : Int) * (-51156518385 : Int) * (4613331520628414659185889 : Int) = (2616989373274843008225 : Int) * 2147866737167 * 2147866737167 := rfl
  have hBridge6 : (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) = N3.frac (2616989373274843008225) (4613331520628414659185889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F01LogY ^ 2) = (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) := pow_two q11EdgeS000G022082F01LogY
  have hBridge8 : (q11EdgeS000G022082F01LogY ^ 2) = N3.frac (2616989373274843008225) (4613331520628414659185889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F01LogH3 = N3.frac (234214444412615884352902533822558810426848501050231) (1638777734380223414677664850248615331011875767464717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F01LogH4 = N3.frac (50770199631272034838118804) (456719820542213051259403011) := rfl
  have hInt19 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456719820542213051259403011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234111104911460487811094978606945047287410823923531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2616989373274843008225 : Int) * (50770199631272034838118804 : Int) * (234111104911460487811094978606945047287410823923531 : Int) = (14762785879342363115365030801966162776811018100 : Int) * 4613331520628414659185889 * 456719820542213051259403011 := rfl
  have hBridge23 : ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH4) = N3.frac (14762785879342363115365030801966162776811018100) (234111104911460487811094978606945047287410823923531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234111104911460487811094978606945047287410823923531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1638777734380223414677664850248615331011875767464717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 234111104911460487811094978606945047287410823923531 + (14762785879342363115365030801966162776811018100 : Int) * 7) * (1638777734380223414677664850248615331011875767464717 : Int) = (234214444412615884352902533822558810426848501050231 : Int) * 7 * 234111104911460487811094978606945047287410823923531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH4)) = N3.frac (234214444412615884352902533822558810426848501050231) (1638777734380223414677664850248615331011875767464717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1638777734380223414677664850248615331011875767464717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1638777734380223414677664850248615331011875767464717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234214444412615884352902533822558810426848501050231 : Int) * 1638777734380223414677664850248615331011875767464717 = (234214444412615884352902533822558810426848501050231 : Int) * 1638777734380223414677664850248615331011875767464717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH4)) = q11EdgeS000G022082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F01LogY ^ 2) 3 2 q11EdgeS000G022082F01LogH4 q11EdgeS000G022082F01LogH3 q11EdgeS000G022082F01LogH4_exact hBridge32
theorem q11EdgeS000G022082F01LogH2_exact : hsum (q11EdgeS000G022082F01LogY ^ 2) 2 4 = q11EdgeS000G022082F01LogH2 := by
  have hBridge1 : q11EdgeS000G022082F01LogY = N3.frac (-51156518385) (2147866737167) := rfl
  have hInt2 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51156518385 : Int) * (-51156518385 : Int) * (4613331520628414659185889 : Int) = (2616989373274843008225 : Int) * 2147866737167 * 2147866737167 := rfl
  have hBridge6 : (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) = N3.frac (2616989373274843008225) (4613331520628414659185889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F01LogY ^ 2) = (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) := pow_two q11EdgeS000G022082F01LogY
  have hBridge8 : (q11EdgeS000G022082F01LogY ^ 2) = N3.frac (2616989373274843008225) (4613331520628414659185889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F01LogH2 = N3.frac (1080469951554397247285892369702897077800129869591686420947237243632015361184) (5400160698085931639290338086709073317877575772983595939005721430446251270295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F01LogH3 = N3.frac (234214444412615884352902533822558810426848501050231) (1638777734380223414677664850248615331011875767464717) := rfl
  have hInt19 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1638777734380223414677664850248615331011875767464717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1080032139617186327858067617341814663575515154596719187801144286089250254059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2616989373274843008225 : Int) * (234214444412615884352902533822558810426848501050231 : Int) * (1080032139617186327858067617341814663575515154596719187801144286089250254059 : Int) = (87562387442183885564950472216482844922942998993446629218591508553021425 : Int) * 4613331520628414659185889 * 1638777734380223414677664850248615331011875767464717 := rfl
  have hBridge23 : ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH3) = N3.frac (87562387442183885564950472216482844922942998993446629218591508553021425) (1080032139617186327858067617341814663575515154596719187801144286089250254059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1080032139617186327858067617341814663575515154596719187801144286089250254059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5400160698085931639290338086709073317877575772983595939005721430446251270295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1080032139617186327858067617341814663575515154596719187801144286089250254059 + (87562387442183885564950472216482844922942998993446629218591508553021425 : Int) * 5) * (5400160698085931639290338086709073317877575772983595939005721430446251270295 : Int) = (1080469951554397247285892369702897077800129869591686420947237243632015361184 : Int) * 5 * 1080032139617186327858067617341814663575515154596719187801144286089250254059 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH3)) = N3.frac (1080469951554397247285892369702897077800129869591686420947237243632015361184) (5400160698085931639290338086709073317877575772983595939005721430446251270295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5400160698085931639290338086709073317877575772983595939005721430446251270295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5400160698085931639290338086709073317877575772983595939005721430446251270295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1080469951554397247285892369702897077800129869591686420947237243632015361184 : Int) * 5400160698085931639290338086709073317877575772983595939005721430446251270295 = (1080469951554397247285892369702897077800129869591686420947237243632015361184 : Int) * 5400160698085931639290338086709073317877575772983595939005721430446251270295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH3)) = q11EdgeS000G022082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F01LogY ^ 2) 2 3 q11EdgeS000G022082F01LogH3 q11EdgeS000G022082F01LogH2 q11EdgeS000G022082F01LogH3_exact hBridge32
theorem q11EdgeS000G022082F01LogH1_exact : hsum (q11EdgeS000G022082F01LogY ^ 2) 1 5 = q11EdgeS000G022082F01LogH1 := by
  have hBridge1 : q11EdgeS000G022082F01LogY = N3.frac (-51156518385) (2147866737167) := rfl
  have hInt2 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51156518385 : Int) * (-51156518385 : Int) * (4613331520628414659185889 : Int) = (2616989373274843008225 : Int) * 2147866737167 * 2147866737167 := rfl
  have hBridge6 : (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) = N3.frac (2616989373274843008225) (4613331520628414659185889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F01LogY ^ 2) = (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) := pow_two q11EdgeS000G022082F01LogY
  have hBridge8 : (q11EdgeS000G022082F01LogY ^ 2) = N3.frac (2616989373274843008225) (4613331520628414659185889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F01LogH1 = N3.frac (4984242860016530834171627794923084102538372289812238061557289882882285600748634510861646023632416491) (14947638938963143346844054169607943338763381727532331540883310803731234929016402575540983474073320353) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F01LogH2 = N3.frac (1080469951554397247285892369702897077800129869591686420947237243632015361184) (5400160698085931639290338086709073317877575772983595939005721430446251270295) := rfl
  have hInt19 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5400160698085931639290338086709073317877575772983595939005721430446251270295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4982546312987714448948018056535981112921127242510777180294436934577078309672134191846994491357773451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2616989373274843008225 : Int) * (1080469951554397247285892369702897077800129869591686420947237243632015361184 : Int) * (4982546312987714448948018056535981112921127242510777180294436934577078309672134191846994491357773451 : Int) = (565515676272128407869912795700996539081682433820293754284316101735763692166773004883844091547680 : Int) * 4613331520628414659185889 * 5400160698085931639290338086709073317877575772983595939005721430446251270295 := rfl
  have hBridge23 : ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH2) = N3.frac (565515676272128407869912795700996539081682433820293754284316101735763692166773004883844091547680) (4982546312987714448948018056535981112921127242510777180294436934577078309672134191846994491357773451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4982546312987714448948018056535981112921127242510777180294436934577078309672134191846994491357773451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14947638938963143346844054169607943338763381727532331540883310803731234929016402575540983474073320353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4982546312987714448948018056535981112921127242510777180294436934577078309672134191846994491357773451 + (565515676272128407869912795700996539081682433820293754284316101735763692166773004883844091547680 : Int) * 3) * (14947638938963143346844054169607943338763381727532331540883310803731234929016402575540983474073320353 : Int) = (4984242860016530834171627794923084102538372289812238061557289882882285600748634510861646023632416491 : Int) * 3 * 4982546312987714448948018056535981112921127242510777180294436934577078309672134191846994491357773451 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH2)) = N3.frac (4984242860016530834171627794923084102538372289812238061557289882882285600748634510861646023632416491) (14947638938963143346844054169607943338763381727532331540883310803731234929016402575540983474073320353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14947638938963143346844054169607943338763381727532331540883310803731234929016402575540983474073320353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14947638938963143346844054169607943338763381727532331540883310803731234929016402575540983474073320353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4984242860016530834171627794923084102538372289812238061557289882882285600748634510861646023632416491 : Int) * 14947638938963143346844054169607943338763381727532331540883310803731234929016402575540983474073320353 = (4984242860016530834171627794923084102538372289812238061557289882882285600748634510861646023632416491 : Int) * 14947638938963143346844054169607943338763381727532331540883310803731234929016402575540983474073320353 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH2)) = q11EdgeS000G022082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F01LogY ^ 2) 1 4 q11EdgeS000G022082F01LogH2 q11EdgeS000G022082F01LogH1 q11EdgeS000G022082F01LogH2_exact hBridge32
theorem q11EdgeS000G022082F01LogH0_exact : hsum (q11EdgeS000G022082F01LogY ^ 2) 0 6 = q11EdgeS000G022082F01LogH0 := by
  have hBridge1 : q11EdgeS000G022082F01LogY = N3.frac (-51156518385) (2147866737167) := rfl
  have hInt2 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51156518385 : Int) * (-51156518385 : Int) * (4613331520628414659185889 : Int) = (2616989373274843008225 : Int) * 2147866737167 * 2147866737167 := rfl
  have hBridge6 : (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) = N3.frac (2616989373274843008225) (4613331520628414659185889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F01LogY ^ 2) = (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) := pow_two q11EdgeS000G022082F01LogY
  have hBridge8 : (q11EdgeS000G022082F01LogY ^ 2) = N3.frac (2616989373274843008225) (4613331520628414659185889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082F01LogH0 = N3.frac (22990485862229941673944979905314971053707391618098637509903887399993889735394690036327062269704983503782250860191094204245764) (22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082F01LogH1 = N3.frac (4984242860016530834171627794923084102538372289812238061557289882882285600748634510861646023632416491) (14947638938963143346844054169607943338763381727532331540883310803731234929016402575540983474073320353) := rfl
  have hInt19 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14947638938963143346844054169607943338763381727532331540883310803731234929016402575540983474073320353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2616989373274843008225 : Int) * (4984242860016530834171627794923084102538372289812238061557289882882285600748634510861646023632416491 : Int) * (22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939 : Int) = (4347903532828090699574965368372444419276615474797541257022841494480534768899940889086445579386669015055730977670846212825 : Int) * 4613331520628414659185889 * 14947638938963143346844054169607943338763381727532331540883310803731234929016402575540983474073320353 := rfl
  have hBridge23 : ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH1) = N3.frac (4347903532828090699574965368372444419276615474797541257022841494480534768899940889086445579386669015055730977670846212825) (22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939 + (4347903532828090699574965368372444419276615474797541257022841494480534768899940889086445579386669015055730977670846212825 : Int) * 1) * (22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939 : Int) = (22990485862229941673944979905314971053707391618098637509903887399993889735394690036327062269704983503782250860191094204245764 : Int) * 1 * 22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH1)) = N3.frac (22990485862229941673944979905314971053707391618098637509903887399993889735394690036327062269704983503782250860191094204245764) (22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22990485862229941673944979905314971053707391618098637509903887399993889735394690036327062269704983503782250860191094204245764 : Int) * 22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939 = (22990485862229941673944979905314971053707391618098637509903887399993889735394690036327062269704983503782250860191094204245764 : Int) * 22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082F01LogY ^ 2) * q11EdgeS000G022082F01LogH1)) = q11EdgeS000G022082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082F01LogY ^ 2) 0 5 q11EdgeS000G022082F01LogH1 q11EdgeS000G022082F01LogH0 q11EdgeS000G022082F01LogH1_exact hBridge32
theorem q11EdgeS000G022082F01LogP0_exact : (q11EdgeS000G022082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G022082F01LogP0 := by
  have hBridge1 : q11EdgeS000G022082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G022082F01LogP1_exact : (q11EdgeS000G022082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G022082F01LogP1 := by
  have hBridge1 : q11EdgeS000G022082F01LogP1 = N3.frac (2616989373274843008225) (4613331520628414659185889) := rfl
  have hBridge2 : q11EdgeS000G022082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082F01LogY = N3.frac (-51156518385) (2147866737167) := rfl
  have hInt4 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51156518385 : Int) * (-51156518385 : Int) * (4613331520628414659185889 : Int) = (2616989373274843008225 : Int) * 2147866737167 * 2147866737167 := rfl
  have hBridge8 : (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) = N3.frac (2616989373274843008225) (4613331520628414659185889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F01LogY ^ 2) = (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) := pow_two q11EdgeS000G022082F01LogY
  have hBridge10 : (q11EdgeS000G022082F01LogY ^ 2) = N3.frac (2616989373274843008225) (4613331520628414659185889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2616989373274843008225 : Int) * (4613331520628414659185889 : Int) = (2616989373274843008225 : Int) * 1 * 4613331520628414659185889 := rfl
  have hBridge15 : (q11EdgeS000G022082F01LogP0 * (q11EdgeS000G022082F01LogY ^ 2)) = N3.frac (2616989373274843008225) (4613331520628414659185889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2616989373274843008225 : Int) * 4613331520628414659185889 = (2616989373274843008225 : Int) * 4613331520628414659185889 := rfl
  have hBridge19 : (q11EdgeS000G022082F01LogP0 * (q11EdgeS000G022082F01LogY ^ 2)) = q11EdgeS000G022082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F01LogY ^ 2) 0 q11EdgeS000G022082F01LogP0 q11EdgeS000G022082F01LogP1 q11EdgeS000G022082F01LogP0_exact hBridge19
theorem q11EdgeS000G022082F01LogP2_exact : (q11EdgeS000G022082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G022082F01LogP2 := by
  have hBridge1 : q11EdgeS000G022082F01LogP2 = N3.frac (6848633379833455592611891865020167417650625) (21282827719223680710099543509722277026128256720321) := rfl
  have hBridge2 : q11EdgeS000G022082F01LogP1 = N3.frac (2616989373274843008225) (4613331520628414659185889) := rfl
  have hBridge3 : q11EdgeS000G022082F01LogY = N3.frac (-51156518385) (2147866737167) := rfl
  have hInt4 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51156518385 : Int) * (-51156518385 : Int) * (4613331520628414659185889 : Int) = (2616989373274843008225 : Int) * 2147866737167 * 2147866737167 := rfl
  have hBridge8 : (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) = N3.frac (2616989373274843008225) (4613331520628414659185889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F01LogY ^ 2) = (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) := pow_two q11EdgeS000G022082F01LogY
  have hBridge10 : (q11EdgeS000G022082F01LogY ^ 2) = N3.frac (2616989373274843008225) (4613331520628414659185889) := hBridge9.trans hBridge8
  have hInt11 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21282827719223680710099543509722277026128256720321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2616989373274843008225 : Int) * (2616989373274843008225 : Int) * (21282827719223680710099543509722277026128256720321 : Int) = (6848633379833455592611891865020167417650625 : Int) * 4613331520628414659185889 * 4613331520628414659185889 := rfl
  have hBridge15 : (q11EdgeS000G022082F01LogP1 * (q11EdgeS000G022082F01LogY ^ 2)) = N3.frac (6848633379833455592611891865020167417650625) (21282827719223680710099543509722277026128256720321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21282827719223680710099543509722277026128256720321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21282827719223680710099543509722277026128256720321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6848633379833455592611891865020167417650625 : Int) * 21282827719223680710099543509722277026128256720321 = (6848633379833455592611891865020167417650625 : Int) * 21282827719223680710099543509722277026128256720321 := rfl
  have hBridge19 : (q11EdgeS000G022082F01LogP1 * (q11EdgeS000G022082F01LogY ^ 2)) = q11EdgeS000G022082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F01LogY ^ 2) 1 q11EdgeS000G022082F01LogP1 q11EdgeS000G022082F01LogP2 q11EdgeS000G022082F01LogP1_exact hBridge19
theorem q11EdgeS000G022082F01LogP3_exact : (q11EdgeS000G022082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G022082F01LogP3 := by
  have hBridge1 : q11EdgeS000G022082F01LogP3 = N3.frac (17922800776479524796076314308753331007763086715168352737051390625) (98184739965198757078006147031074060325046832236065380709194935099022750369) := rfl
  have hBridge2 : q11EdgeS000G022082F01LogP2 = N3.frac (6848633379833455592611891865020167417650625) (21282827719223680710099543509722277026128256720321) := rfl
  have hBridge3 : q11EdgeS000G022082F01LogY = N3.frac (-51156518385) (2147866737167) := rfl
  have hInt4 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51156518385 : Int) * (-51156518385 : Int) * (4613331520628414659185889 : Int) = (2616989373274843008225 : Int) * 2147866737167 * 2147866737167 := rfl
  have hBridge8 : (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) = N3.frac (2616989373274843008225) (4613331520628414659185889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F01LogY ^ 2) = (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) := pow_two q11EdgeS000G022082F01LogY
  have hBridge10 : (q11EdgeS000G022082F01LogY ^ 2) = N3.frac (2616989373274843008225) (4613331520628414659185889) := hBridge9.trans hBridge8
  have hInt11 : (21282827719223680710099543509722277026128256720321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98184739965198757078006147031074060325046832236065380709194935099022750369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6848633379833455592611891865020167417650625 : Int) * (2616989373274843008225 : Int) * (98184739965198757078006147031074060325046832236065380709194935099022750369 : Int) = (17922800776479524796076314308753331007763086715168352737051390625 : Int) * 21282827719223680710099543509722277026128256720321 * 4613331520628414659185889 := rfl
  have hBridge15 : (q11EdgeS000G022082F01LogP2 * (q11EdgeS000G022082F01LogY ^ 2)) = N3.frac (17922800776479524796076314308753331007763086715168352737051390625) (98184739965198757078006147031074060325046832236065380709194935099022750369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98184739965198757078006147031074060325046832236065380709194935099022750369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98184739965198757078006147031074060325046832236065380709194935099022750369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17922800776479524796076314308753331007763086715168352737051390625 : Int) * 98184739965198757078006147031074060325046832236065380709194935099022750369 = (17922800776479524796076314308753331007763086715168352737051390625 : Int) * 98184739965198757078006147031074060325046832236065380709194935099022750369 := rfl
  have hBridge19 : (q11EdgeS000G022082F01LogP2 * (q11EdgeS000G022082F01LogY ^ 2)) = q11EdgeS000G022082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F01LogY ^ 2) 2 q11EdgeS000G022082F01LogP2 q11EdgeS000G022082F01LogP3 q11EdgeS000G022082F01LogP2_exact hBridge19
theorem q11EdgeS000G022082F01LogP4_exact : (q11EdgeS000G022082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G022082F01LogP4 := by
  have hBridge1 : q11EdgeS000G022082F01LogP4 = N3.frac (46903779171369021224646705063087402026955755378935834599687356424065944740794562890625) (452958755726155858995274368775998282992829749319161561844948812234279846333830381076999499214343041) := rfl
  have hBridge2 : q11EdgeS000G022082F01LogP3 = N3.frac (17922800776479524796076314308753331007763086715168352737051390625) (98184739965198757078006147031074060325046832236065380709194935099022750369) := rfl
  have hBridge3 : q11EdgeS000G022082F01LogY = N3.frac (-51156518385) (2147866737167) := rfl
  have hInt4 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51156518385 : Int) * (-51156518385 : Int) * (4613331520628414659185889 : Int) = (2616989373274843008225 : Int) * 2147866737167 * 2147866737167 := rfl
  have hBridge8 : (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) = N3.frac (2616989373274843008225) (4613331520628414659185889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F01LogY ^ 2) = (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) := pow_two q11EdgeS000G022082F01LogY
  have hBridge10 : (q11EdgeS000G022082F01LogY ^ 2) = N3.frac (2616989373274843008225) (4613331520628414659185889) := hBridge9.trans hBridge8
  have hInt11 : (98184739965198757078006147031074060325046832236065380709194935099022750369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (452958755726155858995274368775998282992829749319161561844948812234279846333830381076999499214343041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17922800776479524796076314308753331007763086715168352737051390625 : Int) * (2616989373274843008225 : Int) * (452958755726155858995274368775998282992829749319161561844948812234279846333830381076999499214343041 : Int) = (46903779171369021224646705063087402026955755378935834599687356424065944740794562890625 : Int) * 98184739965198757078006147031074060325046832236065380709194935099022750369 * 4613331520628414659185889 := rfl
  have hBridge15 : (q11EdgeS000G022082F01LogP3 * (q11EdgeS000G022082F01LogY ^ 2)) = N3.frac (46903779171369021224646705063087402026955755378935834599687356424065944740794562890625) (452958755726155858995274368775998282992829749319161561844948812234279846333830381076999499214343041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (452958755726155858995274368775998282992829749319161561844948812234279846333830381076999499214343041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (452958755726155858995274368775998282992829749319161561844948812234279846333830381076999499214343041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46903779171369021224646705063087402026955755378935834599687356424065944740794562890625 : Int) * 452958755726155858995274368775998282992829749319161561844948812234279846333830381076999499214343041 = (46903779171369021224646705063087402026955755378935834599687356424065944740794562890625 : Int) * 452958755726155858995274368775998282992829749319161561844948812234279846333830381076999499214343041 := rfl
  have hBridge19 : (q11EdgeS000G022082F01LogP3 * (q11EdgeS000G022082F01LogY ^ 2)) = q11EdgeS000G022082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F01LogY ^ 2) 3 q11EdgeS000G022082F01LogP3 q11EdgeS000G022082F01LogP4 q11EdgeS000G022082F01LogP3_exact hBridge19
theorem q11EdgeS000G022082F01LogP5_exact : (q11EdgeS000G022082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G022082F01LogP5 := by
  have hBridge1 : q11EdgeS000G022082F01LogP5 = N3.frac (122746691657902650170892032414520799607095151347051149543591470464872970521952673699282381869708326650390625) (2089648905336101234840491358176963509935283182056712724422442232590855381875071826857997802193236075887926829928493032548449) := rfl
  have hBridge2 : q11EdgeS000G022082F01LogP4 = N3.frac (46903779171369021224646705063087402026955755378935834599687356424065944740794562890625) (452958755726155858995274368775998282992829749319161561844948812234279846333830381076999499214343041) := rfl
  have hBridge3 : q11EdgeS000G022082F01LogY = N3.frac (-51156518385) (2147866737167) := rfl
  have hInt4 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51156518385 : Int) * (-51156518385 : Int) * (4613331520628414659185889 : Int) = (2616989373274843008225 : Int) * 2147866737167 * 2147866737167 := rfl
  have hBridge8 : (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) = N3.frac (2616989373274843008225) (4613331520628414659185889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F01LogY ^ 2) = (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) := pow_two q11EdgeS000G022082F01LogY
  have hBridge10 : (q11EdgeS000G022082F01LogY ^ 2) = N3.frac (2616989373274843008225) (4613331520628414659185889) := hBridge9.trans hBridge8
  have hInt11 : (452958755726155858995274368775998282992829749319161561844948812234279846333830381076999499214343041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2089648905336101234840491358176963509935283182056712724422442232590855381875071826857997802193236075887926829928493032548449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46903779171369021224646705063087402026955755378935834599687356424065944740794562890625 : Int) * (2616989373274843008225 : Int) * (2089648905336101234840491358176963509935283182056712724422442232590855381875071826857997802193236075887926829928493032548449 : Int) = (122746691657902650170892032414520799607095151347051149543591470464872970521952673699282381869708326650390625 : Int) * 452958755726155858995274368775998282992829749319161561844948812234279846333830381076999499214343041 * 4613331520628414659185889 := rfl
  have hBridge15 : (q11EdgeS000G022082F01LogP4 * (q11EdgeS000G022082F01LogY ^ 2)) = N3.frac (122746691657902650170892032414520799607095151347051149543591470464872970521952673699282381869708326650390625) (2089648905336101234840491358176963509935283182056712724422442232590855381875071826857997802193236075887926829928493032548449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2089648905336101234840491358176963509935283182056712724422442232590855381875071826857997802193236075887926829928493032548449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2089648905336101234840491358176963509935283182056712724422442232590855381875071826857997802193236075887926829928493032548449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122746691657902650170892032414520799607095151347051149543591470464872970521952673699282381869708326650390625 : Int) * 2089648905336101234840491358176963509935283182056712724422442232590855381875071826857997802193236075887926829928493032548449 = (122746691657902650170892032414520799607095151347051149543591470464872970521952673699282381869708326650390625 : Int) * 2089648905336101234840491358176963509935283182056712724422442232590855381875071826857997802193236075887926829928493032548449 := rfl
  have hBridge19 : (q11EdgeS000G022082F01LogP4 * (q11EdgeS000G022082F01LogY ^ 2)) = q11EdgeS000G022082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F01LogY ^ 2) 4 q11EdgeS000G022082F01LogP4 q11EdgeS000G022082F01LogP5 q11EdgeS000G022082F01LogP4_exact hBridge19
theorem q11EdgeS000G022082F01LogP6_exact : (q11EdgeS000G022082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G022082F01LogP6 := by
  have hBridge1 : q11EdgeS000G022082F01LogP6 = N3.frac (321226787673375056950685559726340239979721693210905922693047877383520949163909336690703812319747170310498788423752422246337890625) (9640243162033698025265513038211184316958762547739712901982090447798794676136849996601403383705632076805703086150304375113341472733867120641289636161) := rfl
  have hBridge2 : q11EdgeS000G022082F01LogP5 = N3.frac (122746691657902650170892032414520799607095151347051149543591470464872970521952673699282381869708326650390625) (2089648905336101234840491358176963509935283182056712724422442232590855381875071826857997802193236075887926829928493032548449) := rfl
  have hBridge3 : q11EdgeS000G022082F01LogY = N3.frac (-51156518385) (2147866737167) := rfl
  have hInt4 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51156518385 : Int) * (-51156518385 : Int) * (4613331520628414659185889 : Int) = (2616989373274843008225 : Int) * 2147866737167 * 2147866737167 := rfl
  have hBridge8 : (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) = N3.frac (2616989373274843008225) (4613331520628414659185889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F01LogY ^ 2) = (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) := pow_two q11EdgeS000G022082F01LogY
  have hBridge10 : (q11EdgeS000G022082F01LogY ^ 2) = N3.frac (2616989373274843008225) (4613331520628414659185889) := hBridge9.trans hBridge8
  have hInt11 : (2089648905336101234840491358176963509935283182056712724422442232590855381875071826857997802193236075887926829928493032548449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9640243162033698025265513038211184316958762547739712901982090447798794676136849996601403383705632076805703086150304375113341472733867120641289636161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122746691657902650170892032414520799607095151347051149543591470464872970521952673699282381869708326650390625 : Int) * (2616989373274843008225 : Int) * (9640243162033698025265513038211184316958762547739712901982090447798794676136849996601403383705632076805703086150304375113341472733867120641289636161 : Int) = (321226787673375056950685559726340239979721693210905922693047877383520949163909336690703812319747170310498788423752422246337890625 : Int) * 2089648905336101234840491358176963509935283182056712724422442232590855381875071826857997802193236075887926829928493032548449 * 4613331520628414659185889 := rfl
  have hBridge15 : (q11EdgeS000G022082F01LogP5 * (q11EdgeS000G022082F01LogY ^ 2)) = N3.frac (321226787673375056950685559726340239979721693210905922693047877383520949163909336690703812319747170310498788423752422246337890625) (9640243162033698025265513038211184316958762547739712901982090447798794676136849996601403383705632076805703086150304375113341472733867120641289636161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9640243162033698025265513038211184316958762547739712901982090447798794676136849996601403383705632076805703086150304375113341472733867120641289636161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9640243162033698025265513038211184316958762547739712901982090447798794676136849996601403383705632076805703086150304375113341472733867120641289636161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (321226787673375056950685559726340239979721693210905922693047877383520949163909336690703812319747170310498788423752422246337890625 : Int) * 9640243162033698025265513038211184316958762547739712901982090447798794676136849996601403383705632076805703086150304375113341472733867120641289636161 = (321226787673375056950685559726340239979721693210905922693047877383520949163909336690703812319747170310498788423752422246337890625 : Int) * 9640243162033698025265513038211184316958762547739712901982090447798794676136849996601403383705632076805703086150304375113341472733867120641289636161 := rfl
  have hBridge19 : (q11EdgeS000G022082F01LogP5 * (q11EdgeS000G022082F01LogY ^ 2)) = q11EdgeS000G022082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F01LogY ^ 2) 5 q11EdgeS000G022082F01LogP5 q11EdgeS000G022082F01LogP6 q11EdgeS000G022082F01LogP5_exact hBridge19
def q11EdgeS000G022082F01LogPositive : QI := ⟨((2996108700579 : Rat) / 1099511627776), ((2996108700581 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082F01LogPositive_exact : logPos q11EdgeS000G022082F01LogArgument q11EdgeS000G022082F01LogK = q11EdgeS000G022082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G022082F01LogArgument q11EdgeS000G022082F01LogK q11EdgeS000G022082F01LogDown q11EdgeS000G022082F01LogUp q11EdgeS000G022082F01LogY q11EdgeS000G022082F01LogH0 q11EdgeS000G022082F01LogP6 q11EdgeS000G022082F01LogPositive
    q11EdgeS000G022082F01LogDown_exact q11EdgeS000G022082F01LogUp_exact q11EdgeS000G022082F01LogY_exact q11EdgeS000G022082F01LogH0_exact q11EdgeS000G022082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F01LogDown = N3.frac (1048355109391) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G022082F01LogUp = N3.frac (65522194337) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G022082F01LogY = N3.frac (-51156518385) (2147866737167) := rfl
  have hBridge7 : q11EdgeS000G022082F01LogH0 = N3.frac (22990485862229941673944979905314971053707391618098637509903887399993889735394690036327062269704983503782250860191094204245764) (22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939) := rfl
  have hBridge8 : q11EdgeS000G022082F01LogP6 = N3.frac (321226787673375056950685559726340239979721693210905922693047877383520949163909336690703812319747170310498788423752422246337890625) (9640243162033698025265513038211184316958762547739712901982090447798794676136849996601403383705632076805703086150304375113341472733867120641289636161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048355109391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048355109390 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G022082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2147866737167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147866737166 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51156518385 : Int) * 1 < (0 : Int) * 2147866737167 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51156518384 rfl
  have hBridge16 : q11EdgeS000G022082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G022082F01LogY) = N3.frac (51156518385) (2147866737167) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51156518385) (2147866737167))
  have hInt18 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49371161137417295162466103747008764334151483431317528797305904559309098037445295466839790665187673514297918228232050591196433129241543813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51156518385 : Int) * (22990485862229941673944979905314971053707391618098637509903887399993889735394690036327062269704983503782250860191094204245764 : Int) * (49371161137417295162466103747008764334151483431317528797305904559309098037445295466839790665187673514297918228232050591196433129241543813 : Int) = (-1176113212691248588340644040004700875924725001721657848518848835360757269136381246074741678873202817137358433166047775272765371124371140 : Int) * 2147866737167 * 22986137958697113583245404939946598609288115002623839968646864558499409200625790095437975824125596834767195129213423358032939 := rfl
  have hBridge22 : (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogH0) = N3.frac (-1176113212691248588340644040004700875924725001721657848518848835360757269136381246074741678873202817137358433166047775272765371124371140) (49371161137417295162466103747008764334151483431317528797305904559309098037445295466839790665187673514297918228232050591196433129241543813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (49371161137417295162466103747008764334151483431317528797305904559309098037445295466839790665187673514297918228232050591196433129241543813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49371161137417295162466103747008764334151483431317528797305904559309098037445295466839790665187673514297918228232050591196433129241543813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1176113212691248588340644040004700875924725001721657848518848835360757269136381246074741678873202817137358433166047775272765371124371140 : Int) * (49371161137417295162466103747008764334151483431317528797305904559309098037445295466839790665187673514297918228232050591196433129241543813 : Int) = (-2352226425382497176681288080009401751849450003443315697037697670721514538272762492149483357746405634274716866332095550545530742248742280 : Int) * 1 * 49371161137417295162466103747008764334151483431317528797305904559309098037445295466839790665187673514297918228232050591196433129241543813 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogH0)) = N3.frac (-2352226425382497176681288080009401751849450003443315697037697670721514538272762492149483357746405634274716866332095550545530742248742280) (49371161137417295162466103747008764334151483431317528797305904559309098037445295466839790665187673514297918228232050591196433129241543813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9640243162033698025265513038211184316958762547739712901982090447798794676136849996601403383705632076805703086150304375113341472733867120641289636161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20705957625933801869630008618232953453153058857903617221569605497183475058349426478573571324813009302410039427467036565118617584851593667749947927440139645895887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51156518385 : Int) * (321226787673375056950685559726340239979721693210905922693047877383520949163909336690703812319747170310498788423752422246337890625 : Int) * (20705957625933801869630008618232953453153058857903617221569605497183475058349426478573571324813009302410039427467036565118617584851593667749947927440139645895887 : Int) = (16432844069367502475898167874494540055287944825927038516752292451055315131936178360891144633524735616540757428519915959333067300679931640625 : Int) * 2147866737167 * 9640243162033698025265513038211184316958762547739712901982090447798794676136849996601403383705632076805703086150304375113341472733867120641289636161 := rfl
  have hBridge32 : ((-q11EdgeS000G022082F01LogY) * q11EdgeS000G022082F01LogP6) = N3.frac (16432844069367502475898167874494540055287944825927038516752292451055315131936178360891144633524735616540757428519915959333067300679931640625) (20705957625933801869630008618232953453153058857903617221569605497183475058349426478573571324813009302410039427467036565118617584851593667749947927440139645895887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2147866737167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51156518385 : Int) * (-51156518385 : Int) * (4613331520628414659185889 : Int) = (2616989373274843008225 : Int) * 2147866737167 * 2147866737167 := rfl
  have hBridge37 : (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) = N3.frac (2616989373274843008225) (4613331520628414659185889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G022082F01LogY ^ 2) = (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogY) := pow_two q11EdgeS000G022082F01LogY
  have hBridge39 : (q11EdgeS000G022082F01LogY ^ 2) = N3.frac (2616989373274843008225) (4613331520628414659185889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4613331520628414659185889 - (2616989373274843008225 : Int) * 1) * (4613331520628414659185889 : Int) = (4610714531255139816177664 : Int) * 1 * 4613331520628414659185889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G022082F01LogY ^ 2)) = N3.frac (4610714531255139816177664) (4613331520628414659185889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20705957625933801869630008618232953453153058857903617221569605497183475058349426478573571324813009302410039427467036565118617584851593667749947927440139645895887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4613331520628414659185889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20694211825566269053943358883324932331256353522790255236927761808269685169361167864961045168925343761824761184782294286721357421964086842923414682407120731635712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4610714531255139816177664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16432844069367502475898167874494540055287944825927038516752292451055315131936178360891144633524735616540757428519915959333067300679931640625 : Int) * 4613331520628414659185889 * (20694211825566269053943358883324932331256353522790255236927761808269685169361167864961045168925343761824761184782294286721357421964086842923414682407120731635712 : Int) = (16432844069367502475898167874494540055287944825927038516752292451055315131936178360891144633524735616540757428519915959333067300679931640625 : Int) * 20705957625933801869630008618232953453153058857903617221569605497183475058349426478573571324813009302410039427467036565118617584851593667749947927440139645895887 * (4610714531255139816177664 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G022082F01LogY) * q11EdgeS000G022082F01LogP6) / ((1 : Rat) - (q11EdgeS000G022082F01LogY ^ 2))) = N3.frac (16432844069367502475898167874494540055287944825927038516752292451055315131936178360891144633524735616540757428519915959333067300679931640625) (20694211825566269053943358883324932331256353522790255236927761808269685169361167864961045168925343761824761184782294286721357421964086842923414682407120731635712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20694211825566269053943358883324932331256353522790255236927761808269685169361167864961045168925343761824761184782294286721357421964086842923414682407120731635712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10347105912783134526971679441662466165628176761395127618463880904134842584680583932480522584462671880912380592391147143360678710982043421461707341203560365817856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16432844069367502475898167874494540055287944825927038516752292451055315131936178360891144633524735616540757428519915959333067300679931640625 : Int) * (10347105912783134526971679441662466165628176761395127618463880904134842584680583932480522584462671880912380592391147143360678710982043421461707341203560365817856 : Int) = (16432844069367502475898167874494540055287944825927038516752292451055315131936178360891144633524735616540757428519915959333067300679931640625 : Int) * 1 * 20694211825566269053943358883324932331256353522790255236927761808269685169361167864961045168925343761824761184782294286721357421964086842923414682407120731635712 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G022082F01LogY) * q11EdgeS000G022082F01LogP6) / ((1 : Rat) - (q11EdgeS000G022082F01LogY ^ 2)))) = N3.frac (16432844069367502475898167874494540055287944825927038516752292451055315131936178360891144633524735616540757428519915959333067300679931640625) (10347105912783134526971679441662466165628176761395127618463880904134842584680583932480522584462671880912380592391147143360678710982043421461707341203560365817856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G022082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G022082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G022082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G022082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((65522194337 : Int) * 1099511627776 - (1048355109391 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G022082F01LogUp - q11EdgeS000G022082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048355109391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048355109391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048355109391 : Int) = (1 : Int) * 1099511627776 * (1048355109391 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G022082F01LogUp - q11EdgeS000G022082F01LogDown) / q11EdgeS000G022082F01LogDown) = N3.frac (1) (1048355109391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (49371161137417295162466103747008764334151483431317528797305904559309098037445295466839790665187673514297918228232050591196433129241543813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10347105912783134526971679441662466165628176761395127618463880904134842584680583932480522584462671880912380592391147143360678710982043421461707341203560365817856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2352226425382497176681288080009401751849450003443315697037697670721514538272762492149483357746405634274716866332095550545530742248742280 : Int) * 10347105912783134526971679441662466165628176761395127618463880904134842584680583932480522584462671880912380592391147143360678710982043421461707341203560365817856 - (16432844069367502475898167874494540055287944825927038516752292451055315131936178360891144633524735616540757428519915959333067300679931640625 : Int) * 49371161137417295162466103747008764334151483431317528797305904559309098037445295466839790665187673514297918228232050591196433129241543813) * (113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416 : Int) = (-5422722280156706791866372945370331819056685677578356143394374355067399176040276711747959006796516249353019901453296887740235492410780317533603432978229762263835 : Int) * 49371161137417295162466103747008764334151483431317528797305904559309098037445295466839790665187673514297918228232050591196433129241543813 * 10347105912783134526971679441662466165628176761395127618463880904134842584680583932480522584462671880912380592391147143360678710982043421461707341203560365817856 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082F01LogY) * q11EdgeS000G022082F01LogP6) / ((1 : Rat) - (q11EdgeS000G022082F01LogY ^ 2))))) = N3.frac (-5422722280156706791866372945370331819056685677578356143394374355067399176040276711747959006796516249353019901453296887740235492410780317533603432978229762263835) (113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G022082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (54272730369860877893776165894645275031046840846703721906234116528264650550597392681734918798966117234247296579505261696323140058900107210196867348308164608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5422722280156706791866372945370331819056685677578356143394374355067399176040276711747959006796516249353019901453296887740235492410780317533603432978229762263835 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416) * (54272730369860877893776165894645275031046840846703721906234116528264650550597392681734918798966117234247296579505261696323140058900107210196867348308164608000000000000000000000 : Int) = (147890204666842046892580114400100864547402096435930681912566970942393861241543601826862668537424288685015606612873404443937961742821326274202895152808762702341494283534942569769 : Int) * 113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082F01LogY) * q11EdgeS000G022082F01LogP6) / ((1 : Rat) - (q11EdgeS000G022082F01LogY ^ 2))))) + ((q11EdgeS000G022082F01LogK : Rat) * L2.lo)) = N3.frac (147890204666842046892580114400100864547402096435930681912566970942393861241543601826862668537424288685015606612873404443937961742821326274202895152808762702341494283534942569769) (54272730369860877893776165894645275031046840846703721906234116528264650550597392681734918798966117234247296579505261696323140058900107210196867348308164608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (49371161137417295162466103747008764334151483431317528797305904559309098037445295466839790665187673514297918228232050591196433129241543813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10347105912783134526971679441662466165628176761395127618463880904134842584680583932480522584462671880912380592391147143360678710982043421461707341203560365817856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2352226425382497176681288080009401751849450003443315697037697670721514538272762492149483357746405634274716866332095550545530742248742280 : Int) * 10347105912783134526971679441662466165628176761395127618463880904134842584680583932480522584462671880912380592391147143360678710982043421461707341203560365817856 + (16432844069367502475898167874494540055287944825927038516752292451055315131936178360891144633524735616540757428519915959333067300679931640625 : Int) * 49371161137417295162466103747008764334151483431317528797305904559309098037445295466839790665187673514297918228232050591196433129241543813) * (113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416 : Int) = (-5422722280156706791504850375844246764586925984339476262178039568897004328671726277824742073893920325413414719515752704176338828983342166428275952363271266170085 : Int) * 49371161137417295162466103747008764334151483431317528797305904559309098037445295466839790665187673514297918228232050591196433129241543813 * 10347105912783134526971679441662466165628176761395127618463880904134842584680583932480522584462671880912380592391147143360678710982043421461707341203560365817856 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082F01LogY) * q11EdgeS000G022082F01LogP6) / ((1 : Rat) - (q11EdgeS000G022082F01LogY ^ 2))))) = N3.frac (-5422722280156706791504850375844246764586925984339476262178039568897004328671726277824742073893920325413414719515752704176338828983342166428275952363271266170085) (113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048355109391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5422722280156706791504850375844246764586925984339476262178039568897004328671726277824742073893920325413414719515752704176338828983342166428275952363271266170085 : Int) * 1048355109391 + (1 : Int) * 113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416) * (113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416 : Int) = (-5422722280048138460010064612194930452368329785611513721507373508928509187300882185190586386255323741283639542071280411214475701334980619777680945919041562670309 : Int) * 113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416 * 1048355109391 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082F01LogY) * q11EdgeS000G022082F01LogP6) / ((1 : Rat) - (q11EdgeS000G022082F01LogY ^ 2))))) + ((q11EdgeS000G022082F01LogUp - q11EdgeS000G022082F01LogDown) / q11EdgeS000G022082F01LogDown)) = N3.frac (-5422722280048138460010064612194930452368329785611513721507373508928509187300882185190586386255323741283639542071280411214475701334980619777680945919041562670309) (113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G022082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (54272730369860877893776165894645275031046840846703721906234116528264650550597392681734918798966117234247296579505261696323140058900107210196867348308164608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5422722280048138460010064612194930452368329785611513721507373508928509187300882185190586386255323741283639542071280411214475701334980619777680945919041562670309 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416) * (54272730369860877893776165894645275031046840846703721906234116528264650550597392681734918798966117234247296579505261696323140058900107210196867348308164608000000000000000000000 : Int) = (147890204666893816307630421193951696192354445997335859473933357653342936751545645210622789737159519226768671413659601171350140038500900369005652583048629965247493049009718196951 : Int) * 113818165040614479796688473858287127821909944375346403803102689945483268431486423257285748429089390690036186516302618576967465820802477636078780753239164023996416 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082F01LogY) * q11EdgeS000G022082F01LogP6) / ((1 : Rat) - (q11EdgeS000G022082F01LogY ^ 2))))) + ((q11EdgeS000G022082F01LogUp - q11EdgeS000G022082F01LogDown) / q11EdgeS000G022082F01LogDown)) + ((q11EdgeS000G022082F01LogK : Rat) * L2.hi)) = N3.frac (147890204666893816307630421193951696192354445997335859473933357653342936751545645210622789737159519226768671413659601171350140038500900369005652583048629965247493049009718196951) (54272730369860877893776165894645275031046840846703721906234116528264650550597392681734918798966117234247296579505261696323140058900107210196867348308164608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (54272730369860877893776165894645275031046840846703721906234116528264650550597392681734918798966117234247296579505261696323140058900107210196867348308164608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996108700579 : Int) * 54272730369860877893776165894645275031046840846703721906234116528264650550597392681734918798966117234247296579505261696323140058900107210196867348308164608000000000000000000000 ≤ (147890204666842046892580114400100864547402096435930681912566970942393861241543601826862668537424288685015606612873404443937961742821326274202895152808762702341494283534942569769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46985821010589410456807329687144352964563787298115380628098212829610879673568336690067991070803054919365813108955987448868596969297516640614479556696038285703580261389638303744 rfl
  have hInt115 : (147890204666842046892580114400100864547402096435930681912566970942393861241543601826862668537424288685015606612873404443937961742821326274202895152808762702341494283534942569769 : Int) * 1099511627776 < ((2996108700579 : Int)+1) * 54272730369860877893776165894645275031046840846703721906234116528264650550597392681734918798966117234247296579505261696323140058900107210196867348308164608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7286909359271467436968836207500922066483053548588341278135903698653770877029055991666927728163062314881483470549274247454543089602590569582387791612126322296419738610361696255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082F01LogY) * q11EdgeS000G022082F01LogP6) / ((1 : Rat) - (q11EdgeS000G022082F01LogY ^ 2))))) + ((q11EdgeS000G022082F01LogK : Rat) * L2.lo))) = N3.frac (2996108700579) 1099511627776 := root129_rdn_cert (2996108700579 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (54272730369860877893776165894645275031046840846703721906234116528264650550597392681734918798966117234247296579505261696323140058900107210196867348308164608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996108700581 : Int)-1) * 54272730369860877893776165894645275031046840846703721906234116528264650550597392681734918798966117234247296579505261696323140058900107210196867348308164608000000000000000000000 < (147890204666893816307630421193951696192354445997335859473933357653342936751545645210622789737159519226768671413659601171350140038500900369005652583048629965247493049009718196951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49634164451702708398150733065388638149883392823677642008976912146030319087232847844262425449379549434358844838579043721131398001378973206732832576336320379920599572641770110975 rfl
  have hInt119 : (147890204666893816307630421193951696192354445997335859473933357653342936751545645210622789737159519226768671413659601171350140038500900369005652583048629965247493049009718196951 : Int) * 1099511627776 ≤ (2996108700581 : Int) * 54272730369860877893776165894645275031046840846703721906234116528264650550597392681734918798966117234247296579505261696323140058900107210196867348308164608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4638565918158169495625432829256636881163448023026079897257204382234331463364544837472493349586567799888451740926217975191742057521134003464034771971844228079400427358229889024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082F01LogY) * q11EdgeS000G022082F01LogP6) / ((1 : Rat) - (q11EdgeS000G022082F01LogY ^ 2))))) + ((q11EdgeS000G022082F01LogUp - q11EdgeS000G022082F01LogDown) / q11EdgeS000G022082F01LogDown)) + ((q11EdgeS000G022082F01LogK : Rat) * L2.hi))) = N3.frac (2996108700581) 1099511627776 := root129_rup_cert (2996108700581 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G022082F01LogPositive.lo = N3.frac (2996108700579) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G022082F01LogPositive.hi = N3.frac (2996108700581) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996108700579 : Int) * 1099511627776 = (2996108700579 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082F01LogY) * q11EdgeS000G022082F01LogP6) / ((1 : Rat) - (q11EdgeS000G022082F01LogY ^ 2))))) + ((q11EdgeS000G022082F01LogK : Rat) * L2.lo))) = q11EdgeS000G022082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996108700581 : Int) * 1099511627776 = (2996108700581 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G022082F01LogY * q11EdgeS000G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082F01LogY) * q11EdgeS000G022082F01LogP6) / ((1 : Rat) - (q11EdgeS000G022082F01LogY ^ 2))))) + ((q11EdgeS000G022082F01LogUp - q11EdgeS000G022082F01LogDown) / q11EdgeS000G022082F01LogDown)) + ((q11EdgeS000G022082F01LogK : Rat) * L2.hi))) = q11EdgeS000G022082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G022082F01LogValue : QI := ⟨((2996108700579 : Rat) / 1099511627776), ((2996108700581 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082F01LogValue_exact : logI q11EdgeS000G022082F01LogArgument = q11EdgeS000G022082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G022082F01LogArgument q11EdgeS000G022082F01LogK q11EdgeS000G022082F01LogPositive q11EdgeS000G022082F01LogValue q11EdgeS000G022082F01LogK_exact q11EdgeS000G022082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F01LogArgument = N3.frac (381616612039840455452462276325221665571497081) (25014895867080067763764659912750702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25014895867080067763764659912750702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25014895867080067763764659912750702024999999 rfl
  have hInt7 : (0 : Int) * 25014895867080067763764659912750702025000000 < (381616612039840455452462276325221665571497081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381616612039840455452462276325221665571497080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G022082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082F01LogPositive.lo = N3.frac (2996108700579) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G022082F01LogPositive.hi = N3.frac (2996108700581) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G022082F01LogValue.lo = N3.frac (2996108700579) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G022082F01LogValue.hi = N3.frac (2996108700581) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2996108700579 : Int) * 1099511627776 = (2996108700579 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G022082F01LogPositive.lo = q11EdgeS000G022082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2996108700581 : Int) * 1099511627776 = (2996108700581 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G022082F01LogPositive.hi = q11EdgeS000G022082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G022082F01AtanMagnitude : Rat := ((19534010344724783114741 : Rat) / 197615515650000000000)
def q11EdgeS000G022082F01AtanReduced : Rat := ((197615515650000000000 : Rat) / 19534010344724783114741)
def q11EdgeS000G022082F01AtanRatio : Rat := ((197615515650000000000 : Rat) / 19534010344724783114741)
def q11EdgeS000G022082F01AtanDown : Rat := ((695199531 : Rat) / 68719476736)
def q11EdgeS000G022082F01AtanUp : Rat := ((11123192497 : Rat) / 1099511627776)
def q11EdgeS000G022082F01AtanIndex : Nat := 0
theorem q11EdgeS000G022082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G022082F01AtanArgument = q11EdgeS000G022082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G022082F01AtanArgument = N3.frac (19534010344724783114741) (197615515650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt5 : (0 : Int) * 197615515650000000000 ≤ (19534010344724783114741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19534010344724783114741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G022082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G022082F01AtanMagnitude = N3.frac (19534010344724783114741) (197615515650000000000) := rfl
  have hInt8 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19534010344724783114741 : Int) * 197615515650000000000 = (19534010344724783114741 : Int) * 197615515650000000000 := rfl
  have hBridge11 : q11EdgeS000G022082F01AtanArgument = q11EdgeS000G022082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G022082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G022082F01AtanMagnitude = q11EdgeS000G022082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G022082F01AtanMagnitude = N3.frac (19534010344724783114741) (197615515650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt5 : (1 : Int) * 197615515650000000000 < (19534010344724783114741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19336394829074783114740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G022082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19534010344724783114741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19534010344724783114741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 197615515650000000000 * (19534010344724783114741 : Int) = (197615515650000000000 : Int) * 1 * (19534010344724783114741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G022082F01AtanMagnitude) = N3.frac (197615515650000000000) (19534010344724783114741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G022082F01AtanReduced = N3.frac (197615515650000000000) (19534010344724783114741) := rfl
  have hInt14 : (19534010344724783114741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19534010344724783114741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (197615515650000000000 : Int) * 19534010344724783114741 = (197615515650000000000 : Int) * 19534010344724783114741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G022082F01AtanMagnitude) = q11EdgeS000G022082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G022082F01AtanIndex_exact : atIdx q11EdgeS000G022082F01AtanReduced = q11EdgeS000G022082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G022082F01AtanReduced = N3.frac (197615515650000000000) (19534010344724783114741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19534010344724783114741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19534010344724783114740 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (197615515650000000000 : Int) * 8 < (1 : Int) * 19534010344724783114741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17953086219524783114740 rfl
  have hBridge13 : q11EdgeS000G022082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G022082F01AtanIndex]
theorem q11EdgeS000G022082F01AtanRatio_exact : (q11EdgeS000G022082F01AtanReduced - (q11EdgeS000G022082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G022082F01AtanReduced * ((q11EdgeS000G022082F01AtanIndex : Rat) / 4)) = q11EdgeS000G022082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G022082F01AtanReduced = N3.frac (197615515650000000000) (19534010344724783114741) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G022082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G022082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G022082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G022082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19534010344724783114741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19534010344724783114741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((197615515650000000000 : Int) * 1 - (0 : Int) * 19534010344724783114741) * (19534010344724783114741 : Int) = (197615515650000000000 : Int) * 19534010344724783114741 * 1 := rfl
  have hBridge16 : (q11EdgeS000G022082F01AtanReduced - ((q11EdgeS000G022082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (197615515650000000000) (19534010344724783114741) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19534010344724783114741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197615515650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19534010344724783114741 * 1 := rfl
  have hBridge22 : (q11EdgeS000G022082F01AtanReduced * ((q11EdgeS000G022082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G022082F01AtanReduced * ((q11EdgeS000G022082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19534010344724783114741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19534010344724783114741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (197615515650000000000 : Int) * 1 * (19534010344724783114741 : Int) = (197615515650000000000 : Int) * 19534010344724783114741 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082F01AtanReduced - ((q11EdgeS000G022082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082F01AtanReduced * ((q11EdgeS000G022082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (197615515650000000000) (19534010344724783114741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G022082F01AtanRatio = N3.frac (197615515650000000000) (19534010344724783114741) := rfl
  have hInt35 : (19534010344724783114741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19534010344724783114741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (197615515650000000000 : Int) * 19534010344724783114741 = (197615515650000000000 : Int) * 19534010344724783114741 := rfl
  have hBridge38 : ((q11EdgeS000G022082F01AtanReduced - ((q11EdgeS000G022082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082F01AtanReduced * ((q11EdgeS000G022082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G022082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G022082F01AtanDown_exact : rdn q11EdgeS000G022082F01AtanRatio = q11EdgeS000G022082F01AtanDown := by
  have hBridge1 : q11EdgeS000G022082F01AtanRatio = N3.frac (197615515650000000000) (19534010344724783114741) := rfl
  have hInt2 : 0 < (19534010344724783114741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11123192496 : Int) * 19534010344724783114741 ≤ (197615515650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2896021967285401816464 rfl
  have hInt4 : (197615515650000000000 : Int) * 1099511627776 < ((11123192496 : Int)+1) * 19534010344724783114741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16637988377439381298276 rfl
  have hBridge5 : (rdn q11EdgeS000G022082F01AtanRatio) = N3.frac (11123192496) 1099511627776 := root129_rdn_cert (11123192496 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082F01AtanDown = N3.frac (695199531) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11123192496 : Int) * 68719476736 = (695199531 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G022082F01AtanRatio) = q11EdgeS000G022082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G022082F01AtanUp_exact : rup q11EdgeS000G022082F01AtanRatio = q11EdgeS000G022082F01AtanUp := by
  have hBridge1 : q11EdgeS000G022082F01AtanRatio = N3.frac (197615515650000000000) (19534010344724783114741) := rfl
  have hInt2 : 0 < (19534010344724783114741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11123192497 : Int)-1) * 19534010344724783114741 < (197615515650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2896021967285401816463 rfl
  have hInt4 : (197615515650000000000 : Int) * 1099511627776 ≤ (11123192497 : Int) * 19534010344724783114741 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16637988377439381298277 rfl
  have hBridge5 : (rup q11EdgeS000G022082F01AtanRatio) = N3.frac (11123192497) 1099511627776 := root129_rup_cert (11123192497 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082F01AtanUp = N3.frac (11123192497) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11123192497 : Int) * 1099511627776 = (11123192497 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G022082F01AtanRatio) = q11EdgeS000G022082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G022082F01AtanH0 : Rat := ((904158050381751200429676366702644476997593506074627408185451788514785955280712700404259871103579884195822835477 : Rat) / (385 * 2 ^ 360))
def q11EdgeS000G022082F01AtanH1 : Rat := ((191457689512639198034709234352850610636267945467216888466427418446518243633512222107979209 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS000G022082F01AtanH2 : Rat := ((8108453715473882388554642928055354621013448308916768410941553368997 : Rat) / (385 * 2 ^ 216))
def q11EdgeS000G022082F01AtanH3 : Rat := ((245288672209258062832158991470560665507018455 : Rat) / (77 * 2 ^ 144))
def q11EdgeS000G022082F01AtanH4 : Rat := ((51941681590074973771007 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G022082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082F01AtanP1 : Rat := ((483302387902619961 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G022082F01AtanP2 : Rat := ((233581198152374533225016607995641521 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G022082F01AtanP3 : Rat := ((112890350836197653592290907995894527628988864855000681 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G022082F01AtanP4 : Rat := ((54560176130298856053998364106578340679236675469433589678780532339193441 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G022082F01AtanP5 : Rat := ((26369063408160964205150294636609051756717828299658920951722997936613770317605689486875801 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G022082F01AtanP6 : Rat := ((12744231311919792265651471684201607243862841171576935449654868208307805171917979689928084853858932510463761 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G022082F01AtanH6_exact : hsum (-q11EdgeS000G022082F01AtanDown ^ 2) 6 0 = q11EdgeS000G022082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G022082F01AtanDown = N3.frac (695199531) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (695199531 : Int) * (695199531 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (483302387902619961 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F01AtanDown ^ 2) = (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) := pow_two q11EdgeS000G022082F01AtanDown
  have hBridge8 : (q11EdgeS000G022082F01AtanDown ^ 2) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F01AtanDown ^ 2)) = N3.frac (-483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G022082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G022082F01AtanH5_exact : hsum (-q11EdgeS000G022082F01AtanDown ^ 2) 5 1 = q11EdgeS000G022082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G022082F01AtanDown = N3.frac (695199531) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (695199531 : Int) * (695199531 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (483302387902619961 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F01AtanDown ^ 2) = (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) := pow_two q11EdgeS000G022082F01AtanDown
  have hBridge8 : (q11EdgeS000G022082F01AtanDown ^ 2) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F01AtanDown ^ 2)) = N3.frac (-483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-483302387902619961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH6)) = q11EdgeS000G022082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F01AtanDown ^ 2) 5 0 q11EdgeS000G022082F01AtanH6 q11EdgeS000G022082F01AtanH5 q11EdgeS000G022082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1fae9690ec0f81d8 : q11EdgeS000G022082F01AtanH4 = N3.frac (51941681590074973771007) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G022082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F01AtanH4_exact : hsum (-q11EdgeS000G022082F01AtanDown ^ 2) 4 2 = q11EdgeS000G022082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G022082F01AtanDown = N3.frac (695199531) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (695199531 : Int) * (695199531 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (483302387902619961 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F01AtanDown ^ 2) = (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) := pow_two q11EdgeS000G022082F01AtanDown
  have hBridge8 : (q11EdgeS000G022082F01AtanDown ^ 2) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F01AtanDown ^ 2)) = N3.frac (-483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F01AtanH4 = N3.frac (51941681590074973771007) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1fae9690ec0f81d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-483302387902619961 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-483302387902619961 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH5) = N3.frac (-483302387902619961) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-483302387902619961 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51941681590074973771007 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH5)) = N3.frac (51941681590074973771007) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51941681590074973771007 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51941681590074973771007 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH5)) = q11EdgeS000G022082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F01AtanDown ^ 2) 4 1 q11EdgeS000G022082F01AtanH5 q11EdgeS000G022082F01AtanH4 q11EdgeS000G022082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9053490268096543 : q11EdgeS000G022082F01AtanH3 = N3.frac (245288672209258062832158991470560665507018455) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G022082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F01AtanH3_exact : hsum (-q11EdgeS000G022082F01AtanDown ^ 2) 3 3 = q11EdgeS000G022082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G022082F01AtanDown = N3.frac (695199531) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (695199531 : Int) * (695199531 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (483302387902619961 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F01AtanDown ^ 2) = (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) := pow_two q11EdgeS000G022082F01AtanDown
  have hBridge8 : (q11EdgeS000G022082F01AtanDown ^ 2) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F01AtanDown ^ 2)) = N3.frac (-483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F01AtanH3 = N3.frac (245288672209258062832158991470560665507018455) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_9053490268096543
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F01AtanH4 = N3.frac (51941681590074973771007) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1fae9690ec0f81d8
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-483302387902619961 : Int) * (51941681590074973771007 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-2789282082684532104844218367330151252303 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH4) = N3.frac (-2789282082684532104844218367330151252303) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-2789282082684532104844218367330151252303 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (245288672209258062832158991470560665507018455 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH4)) = N3.frac (245288672209258062832158991470560665507018455) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (245288672209258062832158991470560665507018455 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (245288672209258062832158991470560665507018455 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH4)) = q11EdgeS000G022082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F01AtanDown ^ 2) 3 2 q11EdgeS000G022082F01AtanH4 q11EdgeS000G022082F01AtanH3 q11EdgeS000G022082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e058b802f12ad5fa : q11EdgeS000G022082F01AtanH2 = N3.frac (8108453715473882388554642928055354621013448308916768410941553368997) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G022082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F01AtanH2_exact : hsum (-q11EdgeS000G022082F01AtanDown ^ 2) 2 4 = q11EdgeS000G022082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G022082F01AtanDown = N3.frac (695199531) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (695199531 : Int) * (695199531 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (483302387902619961 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F01AtanDown ^ 2) = (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) := pow_two q11EdgeS000G022082F01AtanDown
  have hBridge8 : (q11EdgeS000G022082F01AtanDown ^ 2) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F01AtanDown ^ 2)) = N3.frac (-483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F01AtanH2 = N3.frac (8108453715473882388554642928055354621013448308916768410941553368997) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e058b802f12ad5fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F01AtanH3 = N3.frac (245288672209258062832158991470560665507018455) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_9053490268096543
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-483302387902619961 : Int) * (245288672209258062832158991470560665507018455 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-118548601004197437009040717453733508294807385102631128078380255 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH3) = N3.frac (-118548601004197437009040717453733508294807385102631128078380255) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-118548601004197437009040717453733508294807385102631128078380255 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8108453715473882388554642928055354621013448308916768410941553368997 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH3)) = N3.frac (8108453715473882388554642928055354621013448308916768410941553368997) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8108453715473882388554642928055354621013448308916768410941553368997 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8108453715473882388554642928055354621013448308916768410941553368997 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH3)) = q11EdgeS000G022082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F01AtanDown ^ 2) 2 3 q11EdgeS000G022082F01AtanH3 q11EdgeS000G022082F01AtanH2 q11EdgeS000G022082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ec3b4efe86b5b134 : q11EdgeS000G022082F01AtanH1 = N3.frac (191457689512639198034709234352850610636267945467216888466427418446518243633512222107979209) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G022082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F01AtanH1_exact : hsum (-q11EdgeS000G022082F01AtanDown ^ 2) 1 5 = q11EdgeS000G022082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G022082F01AtanDown = N3.frac (695199531) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (695199531 : Int) * (695199531 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (483302387902619961 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F01AtanDown ^ 2) = (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) := pow_two q11EdgeS000G022082F01AtanDown
  have hBridge8 : (q11EdgeS000G022082F01AtanDown ^ 2) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F01AtanDown ^ 2)) = N3.frac (-483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F01AtanH1 = N3.frac (191457689512639198034709234352850610636267945467216888466427418446518243633512222107979209) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_ec3b4efe86b5b134
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F01AtanH2 = N3.frac (8108453715473882388554642928055354621013448308916768410941553368997) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e058b802f12ad5fa
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-483302387902619961 : Int) * (8108453715473882388554642928055354621013448308916768410941553368997 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-3918835042886398370977061225137600802557529920660916050404219116054238771042490749117 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH2) = N3.frac (-3918835042886398370977061225137600802557529920660916050404219116054238771042490749117) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-3918835042886398370977061225137600802557529920660916050404219116054238771042490749117 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191457689512639198034709234352850610636267945467216888466427418446518243633512222107979209 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH2)) = N3.frac (191457689512639198034709234352850610636267945467216888466427418446518243633512222107979209) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191457689512639198034709234352850610636267945467216888466427418446518243633512222107979209 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191457689512639198034709234352850610636267945467216888466427418446518243633512222107979209 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH2)) = q11EdgeS000G022082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F01AtanDown ^ 2) 1 4 q11EdgeS000G022082F01AtanH2 q11EdgeS000G022082F01AtanH1 q11EdgeS000G022082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cf6ae6f914843f50 : q11EdgeS000G022082F01AtanH0 = N3.frac (904158050381751200429676366702644476997593506074627408185451788514785955280712700404259871103579884195822835477) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G022082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F01AtanH0_exact : hsum (-q11EdgeS000G022082F01AtanDown ^ 2) 0 6 = q11EdgeS000G022082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G022082F01AtanDown = N3.frac (695199531) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (695199531 : Int) * (695199531 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (483302387902619961 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082F01AtanDown ^ 2) = (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) := pow_two q11EdgeS000G022082F01AtanDown
  have hBridge8 : (q11EdgeS000G022082F01AtanDown ^ 2) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082F01AtanDown ^ 2)) = N3.frac (-483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082F01AtanH0 = N3.frac (904158050381751200429676366702644476997593506074627408185451788514785955280712700404259871103579884195822835477) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_cf6ae6f914843f50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082F01AtanH1 = N3.frac (191457689512639198034709234352850610636267945467216888466427418446518243633512222107979209) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_ec3b4efe86b5b134
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-483302387902619961 : Int) * (191457689512639198034709234352850610636267945467216888466427418446518243633512222107979209 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-30843986174592307773663061250278542044275255075742036855235525114519388411550329264243274556066471472130283 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH1) = N3.frac (-30843986174592307773663061250278542044275255075742036855235525114519388411550329264243274556066471472130283) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-30843986174592307773663061250278542044275255075742036855235525114519388411550329264243274556066471472130283 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (904158050381751200429676366702644476997593506074627408185451788514785955280712700404259871103579884195822835477 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH1)) = N3.frac (904158050381751200429676366702644476997593506074627408185451788514785955280712700404259871103579884195822835477) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (904158050381751200429676366702644476997593506074627408185451788514785955280712700404259871103579884195822835477 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (904158050381751200429676366702644476997593506074627408185451788514785955280712700404259871103579884195822835477 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082F01AtanDown ^ 2)) * q11EdgeS000G022082F01AtanH1)) = q11EdgeS000G022082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082F01AtanDown ^ 2) 0 5 q11EdgeS000G022082F01AtanH1 q11EdgeS000G022082F01AtanH0 q11EdgeS000G022082F01AtanH1_exact hBridge33
theorem q11EdgeS000G022082F01AtanP0_exact : (q11EdgeS000G022082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G022082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G022082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c16a568a77c5ec45 : q11EdgeS000G022082F01AtanP1 = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G022082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F01AtanP1_exact : (q11EdgeS000G022082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G022082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G022082F01AtanP1 = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c16a568a77c5ec45
  have hBridge2 : q11EdgeS000G022082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082F01AtanDown = N3.frac (695199531) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (695199531 : Int) * (695199531 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (483302387902619961 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F01AtanDown ^ 2) = (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) := pow_two q11EdgeS000G022082F01AtanDown
  have hBridge10 : (q11EdgeS000G022082F01AtanDown ^ 2) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (483302387902619961 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (483302387902619961 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F01AtanP0 * (q11EdgeS000G022082F01AtanDown ^ 2)) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (483302387902619961 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (483302387902619961 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F01AtanP0 * (q11EdgeS000G022082F01AtanDown ^ 2)) = q11EdgeS000G022082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F01AtanDown ^ 2) 0 q11EdgeS000G022082F01AtanP0 q11EdgeS000G022082F01AtanP1 q11EdgeS000G022082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_98988dd1d977be4c : q11EdgeS000G022082F01AtanP2 = N3.frac (233581198152374533225016607995641521) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G022082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F01AtanP2_exact : (q11EdgeS000G022082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G022082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G022082F01AtanP2 = N3.frac (233581198152374533225016607995641521) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_98988dd1d977be4c
  have hBridge2 : q11EdgeS000G022082F01AtanP1 = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c16a568a77c5ec45
  have hBridge3 : q11EdgeS000G022082F01AtanDown = N3.frac (695199531) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (695199531 : Int) * (695199531 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (483302387902619961 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F01AtanDown ^ 2) = (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) := pow_two q11EdgeS000G022082F01AtanDown
  have hBridge10 : (q11EdgeS000G022082F01AtanDown ^ 2) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (483302387902619961 : Int) * (483302387902619961 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (233581198152374533225016607995641521 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F01AtanP1 * (q11EdgeS000G022082F01AtanDown ^ 2)) = N3.frac (233581198152374533225016607995641521) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (233581198152374533225016607995641521 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (233581198152374533225016607995641521 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F01AtanP1 * (q11EdgeS000G022082F01AtanDown ^ 2)) = q11EdgeS000G022082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F01AtanDown ^ 2) 1 q11EdgeS000G022082F01AtanP1 q11EdgeS000G022082F01AtanP2 q11EdgeS000G022082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_22c28845e76d7591 : q11EdgeS000G022082F01AtanP3 = N3.frac (112890350836197653592290907995894527628988864855000681) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G022082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F01AtanP3_exact : (q11EdgeS000G022082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G022082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G022082F01AtanP3 = N3.frac (112890350836197653592290907995894527628988864855000681) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_22c28845e76d7591
  have hBridge2 : q11EdgeS000G022082F01AtanP2 = N3.frac (233581198152374533225016607995641521) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_98988dd1d977be4c
  have hBridge3 : q11EdgeS000G022082F01AtanDown = N3.frac (695199531) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (695199531 : Int) * (695199531 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (483302387902619961 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F01AtanDown ^ 2) = (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) := pow_two q11EdgeS000G022082F01AtanDown
  have hBridge10 : (q11EdgeS000G022082F01AtanDown ^ 2) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (233581198152374533225016607995641521 : Int) * (483302387902619961 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (112890350836197653592290907995894527628988864855000681 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F01AtanP2 * (q11EdgeS000G022082F01AtanDown ^ 2)) = N3.frac (112890350836197653592290907995894527628988864855000681) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112890350836197653592290907995894527628988864855000681 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (112890350836197653592290907995894527628988864855000681 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F01AtanP2 * (q11EdgeS000G022082F01AtanDown ^ 2)) = q11EdgeS000G022082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F01AtanDown ^ 2) 2 q11EdgeS000G022082F01AtanP2 q11EdgeS000G022082F01AtanP3 q11EdgeS000G022082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_201cc73ab9ca20bb : q11EdgeS000G022082F01AtanP4 = N3.frac (54560176130298856053998364106578340679236675469433589678780532339193441) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G022082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F01AtanP4_exact : (q11EdgeS000G022082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G022082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G022082F01AtanP4 = N3.frac (54560176130298856053998364106578340679236675469433589678780532339193441) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_201cc73ab9ca20bb
  have hBridge2 : q11EdgeS000G022082F01AtanP3 = N3.frac (112890350836197653592290907995894527628988864855000681) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_22c28845e76d7591
  have hBridge3 : q11EdgeS000G022082F01AtanDown = N3.frac (695199531) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (695199531 : Int) * (695199531 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (483302387902619961 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F01AtanDown ^ 2) = (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) := pow_two q11EdgeS000G022082F01AtanDown
  have hBridge10 : (q11EdgeS000G022082F01AtanDown ^ 2) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112890350836197653592290907995894527628988864855000681 : Int) * (483302387902619961 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (54560176130298856053998364106578340679236675469433589678780532339193441 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F01AtanP3 * (q11EdgeS000G022082F01AtanDown ^ 2)) = N3.frac (54560176130298856053998364106578340679236675469433589678780532339193441) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54560176130298856053998364106578340679236675469433589678780532339193441 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (54560176130298856053998364106578340679236675469433589678780532339193441 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F01AtanP3 * (q11EdgeS000G022082F01AtanDown ^ 2)) = q11EdgeS000G022082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F01AtanDown ^ 2) 3 q11EdgeS000G022082F01AtanP3 q11EdgeS000G022082F01AtanP4 q11EdgeS000G022082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3ef3d1f97ccb34fa : q11EdgeS000G022082F01AtanP5 = N3.frac (26369063408160964205150294636609051756717828299658920951722997936613770317605689486875801) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G022082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F01AtanP5_exact : (q11EdgeS000G022082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G022082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G022082F01AtanP5 = N3.frac (26369063408160964205150294636609051756717828299658920951722997936613770317605689486875801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_3ef3d1f97ccb34fa
  have hBridge2 : q11EdgeS000G022082F01AtanP4 = N3.frac (54560176130298856053998364106578340679236675469433589678780532339193441) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_201cc73ab9ca20bb
  have hBridge3 : q11EdgeS000G022082F01AtanDown = N3.frac (695199531) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (695199531 : Int) * (695199531 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (483302387902619961 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F01AtanDown ^ 2) = (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) := pow_two q11EdgeS000G022082F01AtanDown
  have hBridge10 : (q11EdgeS000G022082F01AtanDown ^ 2) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54560176130298856053998364106578340679236675469433589678780532339193441 : Int) * (483302387902619961 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (26369063408160964205150294636609051756717828299658920951722997936613770317605689486875801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F01AtanP4 * (q11EdgeS000G022082F01AtanDown ^ 2)) = N3.frac (26369063408160964205150294636609051756717828299658920951722997936613770317605689486875801) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26369063408160964205150294636609051756717828299658920951722997936613770317605689486875801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (26369063408160964205150294636609051756717828299658920951722997936613770317605689486875801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F01AtanP4 * (q11EdgeS000G022082F01AtanDown ^ 2)) = q11EdgeS000G022082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F01AtanDown ^ 2) 4 q11EdgeS000G022082F01AtanP4 q11EdgeS000G022082F01AtanP5 q11EdgeS000G022082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7869e1635df16cbb : q11EdgeS000G022082F01AtanP6 = N3.frac (12744231311919792265651471684201607243862841171576935449654868208307805171917979689928084853858932510463761) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G022082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F01AtanP6_exact : (q11EdgeS000G022082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G022082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G022082F01AtanP6 = N3.frac (12744231311919792265651471684201607243862841171576935449654868208307805171917979689928084853858932510463761) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_7869e1635df16cbb
  have hBridge2 : q11EdgeS000G022082F01AtanP5 = N3.frac (26369063408160964205150294636609051756717828299658920951722997936613770317605689486875801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_3ef3d1f97ccb34fa
  have hBridge3 : q11EdgeS000G022082F01AtanDown = N3.frac (695199531) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (695199531 : Int) * (695199531 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (483302387902619961 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082F01AtanDown ^ 2) = (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanDown) := pow_two q11EdgeS000G022082F01AtanDown
  have hBridge10 : (q11EdgeS000G022082F01AtanDown ^ 2) = N3.frac (483302387902619961) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26369063408160964205150294636609051756717828299658920951722997936613770317605689486875801 : Int) * (483302387902619961 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (12744231311919792265651471684201607243862841171576935449654868208307805171917979689928084853858932510463761 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082F01AtanP5 * (q11EdgeS000G022082F01AtanDown ^ 2)) = N3.frac (12744231311919792265651471684201607243862841171576935449654868208307805171917979689928084853858932510463761) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12744231311919792265651471684201607243862841171576935449654868208307805171917979689928084853858932510463761 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (12744231311919792265651471684201607243862841171576935449654868208307805171917979689928084853858932510463761 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082F01AtanP5 * (q11EdgeS000G022082F01AtanDown ^ 2)) = q11EdgeS000G022082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082F01AtanDown ^ 2) 5 q11EdgeS000G022082F01AtanP5 q11EdgeS000G022082F01AtanP6 q11EdgeS000G022082F01AtanP5_exact hBridge19
def q11EdgeS000G022082F01AtanSeries : QI := ⟨((2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057 : Rat) / (385 * 2 ^ 468)), ((2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007 : Rat) / (385 * 2 ^ 468))⟩
def q11EdgeS000G022082F01AtanShifted : QI := ⟨((2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057 : Rat) / (385 * 2 ^ 468)), ((2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007 : Rat) / (385 * 2 ^ 468))⟩
def q11EdgeS000G022082F01AtanPositive : QI := ⟨((8734593531767301500569620483277295006751389477093780577178467771755578774594415711100667990815866384574331769984142845218868980675752940023618415785882351701 : Rat) / (7343292236328125 * 2 ^ 468)), ((8734593531772391631557288698383833366537871553130040376528145950709629350859067298731924062175278093561790240588178422450324974069413731684635936852392609707 : Rat) / (7343292236328125 * 2 ^ 468))⟩
def q11EdgeS000G022082F01AtanValue : QI := ⟨((1715986013119 : Rat) / 1099511627776), ((1715986013121 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ebb0e50531ec3c83 : q11EdgeS000G022082F01AtanSeries.lo = N3.frac (2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G022082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2fe63fe2caf1f314 : q11EdgeS000G022082F01AtanSeries.hi = N3.frac (2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G022082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F01AtanSeries_exact : atser q11EdgeS000G022082F01AtanRatio = q11EdgeS000G022082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G022082F01AtanRatio q11EdgeS000G022082F01AtanDown q11EdgeS000G022082F01AtanUp q11EdgeS000G022082F01AtanH0 q11EdgeS000G022082F01AtanP6 q11EdgeS000G022082F01AtanSeries
    q11EdgeS000G022082F01AtanDown_exact q11EdgeS000G022082F01AtanUp_exact q11EdgeS000G022082F01AtanH0_exact q11EdgeS000G022082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F01AtanDown = N3.frac (695199531) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G022082F01AtanUp = N3.frac (11123192497) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082F01AtanH0 = N3.frac (904158050381751200429676366702644476997593506074627408185451788514785955280712700404259871103579884195822835477) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_cf6ae6f914843f50
  have hBridge7 : q11EdgeS000G022082F01AtanP6 = N3.frac (12744231311919792265651471684201607243862841171576935449654868208307805171917979689928084853858932510463761) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_7869e1635df16cbb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (695199531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 695199531 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G022082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (695199531 : Int) * (904158050381751200429676366702644476997593506074627408185451788514785955280712700404259871103579884195822835477 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (628570252575267805497398008613462456868467293551726625170271644398590382676538442666784972793329187913970347382700561287 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanH0) = N3.frac (628570252575267805497398008613462456868467293551726625170271644398590382676538442666784972793329187913970347382700561287) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (695199531 : Int) * (12744231311919792265651471684201607243862841171576935449654868208307805171917979689928084853858932510463761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8859783631002154292698330524316737465379649810807776055017338490282396459156753850905530014130933421435059239696091 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanP6) = N3.frac (8859783631002154292698330524316737465379649810807776055017338490282396459156753850905530014130933421435059239696091) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8859783631002154292698330524316737465379649810807776055017338490282396459156753850905530014130933421435059239696091 : Int) * 1 * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (681521817769396484053717732639749035798434600831367388847487576175568958396673373146579231856225647802696864592007 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanP6) / (13 : Rat)) = N3.frac (681521817769396484053717732639749035798434600831367388847487576175568958396673373146579231856225647802696864592007) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((628570252575267805497398008613462456868467293551726625170271644398590382676538442666784972793329187913970347382700561287 : Int) * ((1 * 2 ^ 468 : Nat) : Int) - (681521817769396484053717732639749035798434600831367388847487576175568958396673373146579231856225647802696864592007 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanH0) - ((q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanP6) / (13 : Rat))) = N3.frac (2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((628570252575267805497398008613462456868467293551726625170271644398590382676538442666784972793329187913970347382700561287 : Int) * ((1 * 2 ^ 468 : Nat) : Int) + (681521817769396484053717732639749035798434600831367388847487576175568958396673373146579231856225647802696864592007 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (2968339092890351978478375421511875896271286397429107036699225202516221367855064750460729568233063914702598037121684705124625970286305127709447 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanH0) + ((q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanP6) / (13 : Rat))) = N3.frac (2968339092890351978478375421511875896271286397429107036699225202516221367855064750460729568233063914702598037121684705124625970286305127709447) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11123192497 : Int) * 68719476736 - (695199531 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G022082F01AtanUp - q11EdgeS000G022082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((2968339092890351978478375421511875896271286397429107036699225202516221367855064750460729568233063914702598037121684705124625970286305127709447 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 468 : Nat) : Int)) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007 : Int) * ((385 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanH0) + ((q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G022082F01AtanUp - q11EdgeS000G022082F01AtanDown)) = N3.frac (2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G022082F01AtanSeries.lo = N3.frac (2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ebb0e50531ec3c83
  have hBridge52 : q11EdgeS000G022082F01AtanSeries.hi = N3.frac (2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2fe63fe2caf1f314
  have hInt53 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanH0) - ((q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanP6) / (13 : Rat))) = q11EdgeS000G022082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanH0) + ((q11EdgeS000G022082F01AtanDown * q11EdgeS000G022082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G022082F01AtanUp - q11EdgeS000G022082F01AtanDown)) = q11EdgeS000G022082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d787514d825a53bd : q11EdgeS000G022082F01AtanShifted.lo = N3.frac (2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G022082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1250c21c0090a664 : q11EdgeS000G022082F01AtanShifted.hi = N3.frac (2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G022082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F01AtanShifted_exact : atanS q11EdgeS000G022082F01AtanReduced = q11EdgeS000G022082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G022082F01AtanReduced q11EdgeS000G022082F01AtanRatio q11EdgeS000G022082F01AtanIndex q11EdgeS000G022082F01AtanSeries q11EdgeS000G022082F01AtanShifted
    q11EdgeS000G022082F01AtanIndex_exact q11EdgeS000G022082F01AtanRatio_exact q11EdgeS000G022082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F01AtanSeries.lo = N3.frac (2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ebb0e50531ec3c83
  have hBridge5 : q11EdgeS000G022082F01AtanSeries.hi = N3.frac (2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2fe63fe2caf1f314
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 468 : Nat) : Int) + (2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057 : Int) * 1) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057 : Int) * 1 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G022082F01AtanSeries.lo) = N3.frac (2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 468 : Nat) : Int) + (2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007 : Int) * 1) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007 : Int) * 1 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G022082F01AtanSeries.hi) = N3.frac (2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G022082F01AtanShifted.lo = N3.frac (2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d787514d825a53bd
  have hBridge17 : q11EdgeS000G022082F01AtanShifted.hi = N3.frac (2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1250c21c0090a664
  have hInt18 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G022082F01AtanSeries.lo) = q11EdgeS000G022082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G022082F01AtanSeries.hi) = q11EdgeS000G022082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G022082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f7421d40f0458644 : q11EdgeS000G022082F01AtanPositive.lo = N3.frac (8734593531767301500569620483277295006751389477093780577178467771755578774594415711100667990815866384574331769984142845218868980675752940023618415785882351701) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G022082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6275a74ce20c5f27 : q11EdgeS000G022082F01AtanPositive.hi = N3.frac (8734593531772391631557288698383833366537871553130040376528145950709629350859067298731924062175278093561790240588178422450324974069413731684635936852392609707) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G022082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082F01AtanPositive_exact : atanP q11EdgeS000G022082F01AtanMagnitude = q11EdgeS000G022082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G022082F01AtanMagnitude q11EdgeS000G022082F01AtanReduced q11EdgeS000G022082F01AtanShifted q11EdgeS000G022082F01AtanPositive
    q11EdgeS000G022082F01AtanReduced_exact q11EdgeS000G022082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F01AtanMagnitude = N3.frac (19534010344724783114741) (197615515650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt7 : (1 : Int) * 197615515650000000000 < (19534010344724783114741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19336394829074783114740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G022082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G022082F01AtanShifted.lo = N3.frac (2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d787514d825a53bd
  have hBridge24 : q11EdgeS000G022082F01AtanShifted.hi = N3.frac (2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1250c21c0090a664
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 468 : Nat) : Int) - (2968339093157221436537503851746298261495058203884864105204147547876380027489222051337021034450661451290121471513558609179661064074843890400007 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) = (8734593531767301500569620483277295006751389477093780577178467771755578774594415711100667990815866384574331769984142845218868980675752940023618415785882351701 : Int) * 100000000000000000000 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082F01AtanShifted.hi) = N3.frac (8734593531767301500569620483277295006751389477093780577178467771755578774594415711100667990815866384574331769984142845218868980675752940023618415785882351701) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 468 : Nat) : Int) - (2968339092890351978478374896740076213835993676066452904092467637721578727702175337895295913044965949264100714255676175830877162209719391864057 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) = (8734593531772391631557288698383833366537871553130040376528145950709629350859067298731924062175278093561790240588178422450324974069413731684635936852392609707 : Int) * 200000000000000000000 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082F01AtanShifted.lo) = N3.frac (8734593531772391631557288698383833366537871553130040376528145950709629350859067298731924062175278093561790240588178422450324974069413731684635936852392609707) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G022082F01AtanPositive.lo = N3.frac (8734593531767301500569620483277295006751389477093780577178467771755578774594415711100667990815866384574331769984142845218868980675752940023618415785882351701) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f7421d40f0458644
  have hBridge46 : q11EdgeS000G022082F01AtanPositive.hi = N3.frac (8734593531772391631557288698383833366537871553130040376528145950709629350859067298731924062175278093561790240588178422450324974069413731684635936852392609707) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6275a74ce20c5f27
  have hInt47 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (8734593531767301500569620483277295006751389477093780577178467771755578774594415711100667990815866384574331769984142845218868980675752940023618415785882351701 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) = (8734593531767301500569620483277295006751389477093780577178467771755578774594415711100667990815866384574331769984142845218868980675752940023618415785882351701 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082F01AtanShifted.hi) = q11EdgeS000G022082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (8734593531772391631557288698383833366537871553130040376528145950709629350859067298731924062175278093561790240588178422450324974069413731684635936852392609707 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) = (8734593531772391631557288698383833366537871553130040376528145950709629350859067298731924062175278093561790240588178422450324974069413731684635936852392609707 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082F01AtanShifted.lo) = q11EdgeS000G022082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G022082F01AtanValue_exact : atanI q11EdgeS000G022082F01AtanArgument = q11EdgeS000G022082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G022082F01AtanArgument q11EdgeS000G022082F01AtanMagnitude q11EdgeS000G022082F01AtanPositive q11EdgeS000G022082F01AtanValue
    q11EdgeS000G022082F01AtanMagnitude_exact q11EdgeS000G022082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F01AtanArgument = N3.frac (19534010344724783114741) (197615515650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt7 : (0 : Int) * 197615515650000000000 ≤ (19534010344724783114741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19534010344724783114741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G022082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082F01AtanPositive.lo = N3.frac (8734593531767301500569620483277295006751389477093780577178467771755578774594415711100667990815866384574331769984142845218868980675752940023618415785882351701) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f7421d40f0458644
  have hBridge10 : q11EdgeS000G022082F01AtanPositive.hi = N3.frac (8734593531772391631557288698383833366537871553130040376528145950709629350859067298731924062175278093561790240588178422450324974069413731684635936852392609707) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6275a74ce20c5f27
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1715986013119 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) ≤ (8734593531767301500569620483277295006751389477093780577178467771755578774594415711100667990815866384574331769984142845218868980675752940023618415785882351701 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4393914096432349705820658865614005586409463396454568997282279387398076664992345191545829819189173238993899342238378736004017043876509333425878799197432446976 rfl
  have hInt13 : (8734593531767301500569620483277295006751389477093780577178467771755578774594415711100667990815866384574331769984142845218868980675752940023618415785882351701 : Int) * 1099511627776 < ((1715986013119 : Int)+1) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1202744080643823351409134455123629328113575080837780066885195146292845853480818818065841271306806215823972074129870834084199388663823517774121200802567553023 rfl
  have hBridge14 : (rdn q11EdgeS000G022082F01AtanPositive.lo) = N3.frac (1715986013119) 1099511627776 := root129_rdn_cert (1715986013119 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1715986013121 : Int)-1) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) < (8734593531772391631557288698383833366537871553130040376528145950709629350859067298731924062175278093561790240588178422450324974069413731684635936852392609707 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4393914127200314422997370774296417895162238900958020696630379071085051032464252257803740015247665567218631402244071972690880010130357874520944139176228421631 rfl
  have hInt17 : (8734593531772391631557288698383833366537871553130040376528145950709629350859067298731924062175278093561790240588178422450324974069413731684635936852392609707 : Int) * 1099511627776 ≤ (1715986013121 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1202744049875858634232422546441217019360799576334328367537095462605871486008911751807931075248313887599240014124177597397336422409974976679055860823771578368 rfl
  have hBridge18 : (rup q11EdgeS000G022082F01AtanPositive.hi) = N3.frac (1715986013121) 1099511627776 := root129_rup_cert (1715986013121 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G022082F01AtanValue.lo = N3.frac (1715986013119) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G022082F01AtanValue.hi = N3.frac (1715986013121) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715986013119 : Int) * 1099511627776 = (1715986013119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G022082F01AtanPositive.lo) = q11EdgeS000G022082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715986013121 : Int) * 1099511627776 = (1715986013121 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G022082F01AtanPositive.hi) = q11EdgeS000G022082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G022082F01 : EV := ⟨⟨((812182385337 : Rat) / 549755813888), ((1624364770679 : Rat) / 1099511627776)⟩, ⟨((2996108700579 : Rat) / 2199023255552), ((2996108700581 : Rat) / 2199023255552)⟩, ⟨((1715986013119 : Rat) / 1099511627776), ((1715986013121 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G022082F01AtU_exact : edge q11EdgeS000G022082F01U q11EdgeS000G022082Y = q11EdgeS000G022082F01 := by
  refine q11Edge082_exact q11EdgeS000G022082F01U q11EdgeS000G022082Y q11EdgeS000G022082F01LogArgument q11EdgeS000G022082F01AtanArgument q11EdgeS000G022082F01LogValue q11EdgeS000G022082F01AtanValue q11EdgeS000G022082F01
    q11EdgeS000G022082F01LogArgument_exact q11EdgeS000G022082F01AtanArgument_exact q11EdgeS000G022082F01LogValue_exact q11EdgeS000G022082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082F01U = N3.frac (19534010344724783114741) (5001489364887230045000) := rfl
  have hBridge5 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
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
  have hInt17 : 0 < (5001489364887230045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001489364887230044999 rfl
  have hInt18 : (0 : Int) * 5001489364887230045000 ≤ (19534010344724783114741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19534010344724783114741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G022082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000297872977446009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000297872977446008 rfl
  have hInt22 : (0 : Int) * 1000297872977446009 ≤ (39523103130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39523103130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G022082F01LogValue.lo = N3.frac (2996108700579) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G022082F01LogValue.hi = N3.frac (2996108700581) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2996108700579 : Int) * (2199023255552 : Int) = (2996108700579 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F01LogValue.lo) = N3.frac (2996108700579) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2996108700581 : Int) * (2199023255552 : Int) = (2996108700581 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F01LogValue.hi) = N3.frac (2996108700581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G022082F01AtanValue.lo = N3.frac (1715986013119) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G022082F01AtanValue.hi = N3.frac (1715986013121) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2996108700579 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797085445027 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F01LogValue.lo) - (1 : Rat)) = N3.frac (797085445027) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19534010344724783114741 : Int) * (797085445027 : Int) * (10998391425783021450907447459840000 : Int) = (15570275328786975430849385188843007 : Int) * 5001489364887230045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F01LogValue.lo) - (1 : Rat))) = N3.frac (15570275328786975430849385188843007) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39523103130000000 : Int) * (1715986013119 : Int) * (8592493301392985508521443328 : Int) = (529852282547966952831796875 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G022082Y * q11EdgeS000G022082F01AtanValue.lo) = N3.frac (529852282547966952831796875) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15570275328786975430849385188843007 : Int) * 8592493301392985508521443328 + (529852282547966952831796875 : Int) * 10998391425783021450907447459840000) * (10998391425783021450907447459840000 : Int) = (16248486250448373130474085188843007 : Int) * 10998391425783021450907447459840000 * 8592493301392985508521443328 := rfl
  have hBridge57 : ((q11EdgeS000G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F01AtanValue.lo)) = N3.frac (16248486250448373130474085188843007) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2996108700581 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797085445029 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F01LogValue.hi) - (1 : Rat)) = N3.frac (797085445029) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19534010344724783114741 : Int) * (797085445029 : Int) * (10998391425783021450907447459840000 : Int) = (15570275328826043451538834755072489 : Int) * 5001489364887230045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F01LogValue.hi) - (1 : Rat))) = N3.frac (15570275328826043451538834755072489) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (39523103130000000 : Int) * (1715986013121 : Int) * (8592493301392985508521443328 : Int) = (529852282548584501318203125 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G022082Y * q11EdgeS000G022082F01AtanValue.hi) = N3.frac (529852282548584501318203125) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15570275328826043451538834755072489 : Int) * 8592493301392985508521443328 + (529852282548584501318203125 : Int) * 10998391425783021450907447459840000) * (10998391425783021450907447459840000 : Int) = (16248486250488231613226134755072489 : Int) * 10998391425783021450907447459840000 * 8592493301392985508521443328 := rfl
  have hBridge77 : ((q11EdgeS000G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F01AtanValue.hi)) = N3.frac (16248486250488231613226134755072489) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10998391425783021450907447459840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1624364770674 : Int) * 10998391425783021450907447459840000 ≤ (16248486250448373130474085188843007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1520020552483594267561555952402432 rfl
  have hInt80 : (16248486250448373130474085188843007 : Int) * 1099511627776 < ((1624364770674 : Int)+1) * 10998391425783021450907447459840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9478370873299427183345891507437567 rfl
  have hBridge81 : (rdn ((q11EdgeS000G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F01AtanValue.lo))) = N3.frac (1624364770674) 1099511627776 := root129_rdn_cert (1624364770674 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10998391425783021450907447459840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1624364770679 : Int)-1) * 10998391425783021450907447459840000 < (16248486250488231613226134755072489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1351320100739147229144238694334463 rfl
  have hInt84 : (16248486250488231613226134755072489 : Int) * 1099511627776 ≤ (1624364770679 : Int) * 10998391425783021450907447459840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9647071325043874221763208765505536 rfl
  have hBridge85 : (rup ((q11EdgeS000G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F01AtanValue.hi))) = N3.frac (1624364770679) 1099511627776 := root129_rup_cert (1624364770679 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G022082F01.g.lo = N3.frac (812182385337) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1624364770674 : Int) * 549755813888 = (812182385337 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F01AtanValue.lo))) = q11EdgeS000G022082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G022082F01.g.hi = N3.frac (1624364770679) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1624364770679 : Int) * 1099511627776 = (1624364770679 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082F01AtanValue.hi))) = q11EdgeS000G022082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G022082F01.l.lo = N3.frac (2996108700579) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2996108700579 : Int) * 2199023255552 = (2996108700579 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F01LogValue.lo) = q11EdgeS000G022082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G022082F01.l.hi = N3.frac (2996108700581) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2996108700581 : Int) * 2199023255552 = (2996108700581 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082F01LogValue.hi) = q11EdgeS000G022082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G022082F01.a.lo = N3.frac (1715986013119) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1715986013119 : Int) * 1099511627776 = (1715986013119 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G022082F01AtanValue.lo = q11EdgeS000G022082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G022082F01.a.hi = N3.frac (1715986013121) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1715986013121 : Int) * 1099511627776 = (1715986013121 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G022082F01AtanValue.hi = q11EdgeS000G022082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G022082F01_exact : edge (q11EdgeS000G022082X + frequencyEdge 1) q11EdgeS000G022082Y = q11EdgeS000G022082F01 := by
  rw [q11EdgeS000G022082F01U_exact]
  exact q11EdgeS000G022082F01AtU_exact

end Li2Lean.P0.Q11Data
end
