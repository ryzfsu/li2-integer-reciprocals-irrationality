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
def q11EdgeS000G022082E0U : Rat := ((12031776297393938047241 : Rat) / 5001489364887230045000)
def q11EdgeS000G022082E0LogArgument : Rat := ((144802692762556196522639147278218052347712081 : Rat) / 25014895867080067763764659912750702025000000)
def q11EdgeS000G022082E0AtanArgument : Rat := ((12031776297393938047241 : Rat) / 197615515650000000000)
theorem q11EdgeS000G022082E0U_exact : q11EdgeS000G022082X = q11EdgeS000G022082E0U := by
  have hBridge1 : q11EdgeS000G022082X = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hBridge2 : q11EdgeS000G022082E0U = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031776297393938047241 : Int) * 5001489364887230045000 = (12031776297393938047241 : Int) * 5001489364887230045000 := rfl
  have hBridge6 : q11EdgeS000G022082X = q11EdgeS000G022082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G022082E0LogArgument_exact : q11EdgeS000G022082E0U ^ 2 + q11EdgeS000G022082Y ^ 2 = q11EdgeS000G022082E0LogArgument := by
  have hBridge1 : q11EdgeS000G022082E0U = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hInt2 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031776297393938047241 : Int) * (12031776297393938047241 : Int) * (25014895867080067763764659912750702025000000 : Int) = (144763640870530581127716647278218052347712081 : Int) * 5001489364887230045000 * 5001489364887230045000 := rfl
  have hBridge6 : (q11EdgeS000G022082E0U * q11EdgeS000G022082E0U) = N3.frac (144763640870530581127716647278218052347712081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E0U ^ 2) = (q11EdgeS000G022082E0U * q11EdgeS000G022082E0U) := pow_two q11EdgeS000G022082E0U
  have hBridge8 : (q11EdgeS000G022082E0U ^ 2) = N3.frac (144763640870530581127716647278218052347712081) (25014895867080067763764659912750702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144763640870530581127716647278218052347712081 : Int) * 1000595834683202710550586396510028081 + (1562075681024615796900000000000000 : Int) * 25014895867080067763764659912750702025000000) * (25014895867080067763764659912750702025000000 : Int) = (144802692762556196522639147278218052347712081 : Int) * 25014895867080067763764659912750702025000000 * 1000595834683202710550586396510028081 := rfl
  have hBridge21 : ((q11EdgeS000G022082E0U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = N3.frac (144802692762556196522639147278218052347712081) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G022082E0LogArgument = N3.frac (144802692762556196522639147278218052347712081) (25014895867080067763764659912750702025000000) := rfl
  have hInt23 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144802692762556196522639147278218052347712081 : Int) * 25014895867080067763764659912750702025000000 = (144802692762556196522639147278218052347712081 : Int) * 25014895867080067763764659912750702025000000 := rfl
  have hBridge26 : ((q11EdgeS000G022082E0U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = q11EdgeS000G022082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G022082E0AtanArgument_exact : q11EdgeS000G022082E0U / q11EdgeS000G022082Y = q11EdgeS000G022082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G022082E0U = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hBridge2 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (39523103130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031776297393938047241 : Int) * 1000297872977446009 * (197615515650000000000 : Int) = (12031776297393938047241 : Int) * 5001489364887230045000 * (39523103130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G022082E0U / q11EdgeS000G022082Y) = N3.frac (12031776297393938047241) (197615515650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G022082E0AtanArgument = N3.frac (12031776297393938047241) (197615515650000000000) := rfl
  have hInt10 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12031776297393938047241 : Int) * 197615515650000000000 = (12031776297393938047241 : Int) * 197615515650000000000 := rfl
  have hBridge13 : (q11EdgeS000G022082E0U / q11EdgeS000G022082Y) = q11EdgeS000G022082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G022082E0LogK : Int := 3
def q11EdgeS000G022082E0LogDown : Rat := ((397793591845 : Rat) / 549755813888)
def q11EdgeS000G022082E0LogUp : Rat := ((795587183691 : Rat) / 1099511627776)
def q11EdgeS000G022082E0LogY : Rat := ((-151962222043 : Rat) / 947549405733)
theorem q11EdgeS000G022082E0LogK_exact : logRed q11EdgeS000G022082E0LogArgument = q11EdgeS000G022082E0LogK := by
  have hBridge1 : q11EdgeS000G022082E0LogArgument = N3.frac (144802692762556196522639147278218052347712081) (25014895867080067763764659912750702025000000) := rfl
  have hInt2 : (25014895867080067763764659912750702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6971250860229392058634709704691875988462321 : Int) * 144802692762556196522639147278218052347712081 + (-40354191432511997621456941519544493767741905 : Int) * 25014895867080067763764659912750702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G022082E0LogArgument.num = (144802692762556196522639147278218052347712081 : Int) ∧ q11EdgeS000G022082E0LogArgument.den = (25014895867080067763764659912750702025000000 : Nat) := N3.canonical hInt2 (6971250860229392058634709704691875988462321) (-40354191432511997621456941519544493767741905) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144802692762556196522639147278218052347712081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144802692762556196522639147278218052347712081 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144802692762556196522639147278218052347712081 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25014895867080067763764659912750702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25014895867080067763764659912750702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25014895867080067763764659912750702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100059583468320271055058639651002808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144802692762556196522639147278218052347712081 : Int) * 1 * (100059583468320271055058639651002808100000000 : Int) = (144802692762556196522639147278218052347712081 : Int) * 25014895867080067763764659912750702025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G022082E0LogArgument / pow2z (2 : Int)) = N3.frac (144802692762556196522639147278218052347712081) (100059583468320271055058639651002808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100059583468320271055058639651002808100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100059583468320271055058639651002808099999999 rfl
  have hInt41 : (4 : Int) * 100059583468320271055058639651002808100000000 < (144802692762556196522639147278218052347712081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34169744414387505347682883230642924643136242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G022082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G022082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G022082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144802692762556196522639147278218052347712081 : Int) - (Nat.log2 25014895867080067763764659912750702025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G022082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G022082E0LogDown_exact : rdn (q11EdgeS000G022082E0LogArgument / pow2z q11EdgeS000G022082E0LogK) = q11EdgeS000G022082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G022082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G022082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082E0LogArgument = N3.frac (144802692762556196522639147278218052347712081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200119166936640542110117279302005616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144802692762556196522639147278218052347712081 : Int) * 1 * (200119166936640542110117279302005616200000000 : Int) = (144802692762556196522639147278218052347712081 : Int) * 25014895867080067763764659912750702025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082E0LogArgument / pow2z q11EdgeS000G022082E0LogK) = N3.frac (144802692762556196522639147278218052347712081) (200119166936640542110117279302005616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200119166936640542110117279302005616200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795587183690 : Int) * 200119166936640542110117279302005616200000000 ≤ (144802692762556196522639147278218052347712081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195364334019263563846353524380248751690361856 rfl
  have hInt18 : (144802692762556196522639147278218052347712081 : Int) * 1099511627776 < ((795587183690 : Int)+1) * 200119166936640542110117279302005616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4754832917376978263763754921756864509638143 rfl
  have hBridge19 : (rdn (q11EdgeS000G022082E0LogArgument / pow2z q11EdgeS000G022082E0LogK)) = N3.frac (795587183690) 1099511627776 := root129_rdn_cert (795587183690 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082E0LogDown = N3.frac (397793591845) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795587183690 : Int) * 549755813888 = (397793591845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G022082E0LogArgument / pow2z q11EdgeS000G022082E0LogK)) = q11EdgeS000G022082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082E0LogUp_exact : rup (q11EdgeS000G022082E0LogArgument / pow2z q11EdgeS000G022082E0LogK) = q11EdgeS000G022082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G022082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G022082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082E0LogArgument = N3.frac (144802692762556196522639147278218052347712081) (25014895867080067763764659912750702025000000) := rfl
  have hInt10 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200119166936640542110117279302005616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144802692762556196522639147278218052347712081 : Int) * 1 * (200119166936640542110117279302005616200000000 : Int) = (144802692762556196522639147278218052347712081 : Int) * 25014895867080067763764659912750702025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082E0LogArgument / pow2z q11EdgeS000G022082E0LogK) = N3.frac (144802692762556196522639147278218052347712081) (200119166936640542110117279302005616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200119166936640542110117279302005616200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795587183691 : Int)-1) * 200119166936640542110117279302005616200000000 < (144802692762556196522639147278218052347712081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195364334019263563846353524380248751690361855 rfl
  have hInt18 : (144802692762556196522639147278218052347712081 : Int) * 1099511627776 ≤ (795587183691 : Int) * 200119166936640542110117279302005616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4754832917376978263763754921756864509638144 rfl
  have hBridge19 : (rup (q11EdgeS000G022082E0LogArgument / pow2z q11EdgeS000G022082E0LogK)) = N3.frac (795587183691) 1099511627776 := root129_rup_cert (795587183691 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082E0LogUp = N3.frac (795587183691) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795587183691 : Int) * 1099511627776 = (795587183691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G022082E0LogArgument / pow2z q11EdgeS000G022082E0LogK)) = q11EdgeS000G022082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082E0LogY_exact : logCoordinate q11EdgeS000G022082E0LogDown = q11EdgeS000G022082E0LogY := by
  have hBridge1 : q11EdgeS000G022082E0LogDown = N3.frac (397793591845) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((397793591845 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-151962222043 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G022082E0LogDown - (1 : Rat)) = N3.frac (-151962222043) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((397793591845 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (947549405733 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G022082E0LogDown + (1 : Rat)) = N3.frac (947549405733) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-151962222043 : Int) * 549755813888 * (947549405733 : Int) = (-151962222043 : Int) * 549755813888 * (947549405733 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G022082E0LogDown - (1 : Rat)) / (q11EdgeS000G022082E0LogDown + (1 : Rat))) = N3.frac (-151962222043) (947549405733) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G022082E0LogDown = ((q11EdgeS000G022082E0LogDown - (1 : Rat)) / (q11EdgeS000G022082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G022082E0LogDown = N3.frac (-151962222043) (947549405733) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G022082E0LogY = N3.frac (-151962222043) (947549405733) := rfl
  have hInt23 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-151962222043 : Int) * 947549405733 = (-151962222043 : Int) * 947549405733 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G022082E0LogDown = q11EdgeS000G022082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G022082E0LogH0 : Rat := ((10790102151736775496521450513182945726658727409714306958094233806643688345286787104960218318860214963681997121952924342268 : Rat) / 10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565)
def q11EdgeS000G022082E0LogH1 : Rat := ((4033755717583837251243702838120915424215562272982099233510454248382574122474987614423772901405247 : Rat) / 11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085)
def q11EdgeS000G022082E0LogH2 : Rat := ((2703639301304990328671824623774967335988748910867662483108952144422177248 : Rat) / 13269440647230287677282968853067401006692149797772544934442716357985073765)
def q11EdgeS000G022082E0LogH3 : Rat := ((430885658878341979298595821011892276831644383851 : Rat) / 2955826134729726801013650428301157939875350501577)
def q11EdgeS000G022082E0LogH4 : Rat := ((373488195989214455621660 : Rat) / 3292116213118191995313393)
def q11EdgeS000G022082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082E0LogP1 : Rat := ((23092516928246035093849 : Rat) / 897849876304961453267289)
def q11EdgeS000G022082E0LogP2 : Rat := ((533264338081329696323240735619149286237634801 : Rat) / 806134400380834582094631934991224892693277409521)
def q11EdgeS000G022082E0LogP3 : Rat := ((12314415754373022794559700863533976658029576264535429170379823439049 : Rat) / 723787671667106600579071028349130964001389988969411541878693619526458569)
def q11EdgeS000G022082E0LogP4 : Rat := ((284370854269318697345722529293187886127297805302309886348403746122210100792274470646309601 : Rat) / 649852671477367714817248695189173119094142951589392971961487118461763802465619560016148341449441)
def q11EdgeS000G022082E0LogP5 : Rat := ((6566838766114028299301078304116662405172524065040558848690595155809961148906705556993866560461057306367544744249 : Rat) / 583470140702403354658438289269232812194241412166721254926857001591232570554541560772920054932964550368433927435452635449)
def q11EdgeS000G022082E0LogP6 : Rat := ((151644835371550504071993317620121541339967947530337750241346224146265323352073795336472837505080497109591028263449369163511009418024401 : Rat) / 523868593657291306928737358440949160713409798330471518488364732913528443596186669452369708152625772103323871502940604290398389773501046873527761)
theorem q11EdgeS000G022082E0LogH6_exact : hsum (q11EdgeS000G022082E0LogY ^ 2) 6 0 = q11EdgeS000G022082E0LogH6 := by
  have hBridge1 : q11EdgeS000G022082E0LogY = N3.frac (-151962222043) (947549405733) := rfl
  have hInt2 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151962222043 : Int) * (-151962222043 : Int) * (897849876304961453267289 : Int) = (23092516928246035093849 : Int) * 947549405733 * 947549405733 := rfl
  have hBridge6 : (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) = N3.frac (23092516928246035093849) (897849876304961453267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E0LogY ^ 2) = (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) := pow_two q11EdgeS000G022082E0LogY
  have hBridge8 : (q11EdgeS000G022082E0LogY ^ 2) = N3.frac (23092516928246035093849) (897849876304961453267289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G022082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G022082E0LogH5_exact : hsum (q11EdgeS000G022082E0LogY ^ 2) 5 1 = q11EdgeS000G022082E0LogH5 := by
  have hBridge1 : q11EdgeS000G022082E0LogY = N3.frac (-151962222043) (947549405733) := rfl
  have hInt2 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151962222043 : Int) * (-151962222043 : Int) * (897849876304961453267289 : Int) = (23092516928246035093849 : Int) * 947549405733 * 947549405733 := rfl
  have hBridge6 : (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) = N3.frac (23092516928246035093849) (897849876304961453267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E0LogY ^ 2) = (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) := pow_two q11EdgeS000G022082E0LogY
  have hBridge8 : (q11EdgeS000G022082E0LogY ^ 2) = N3.frac (23092516928246035093849) (897849876304961453267289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23092516928246035093849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 897849876304961453267289 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH6)) = q11EdgeS000G022082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082E0LogY ^ 2) 5 0 q11EdgeS000G022082E0LogH6 q11EdgeS000G022082E0LogH5 q11EdgeS000G022082E0LogH6_exact hBridge32
theorem q11EdgeS000G022082E0LogH4_exact : hsum (q11EdgeS000G022082E0LogY ^ 2) 4 2 = q11EdgeS000G022082E0LogH4 := by
  have hBridge1 : q11EdgeS000G022082E0LogY = N3.frac (-151962222043) (947549405733) := rfl
  have hInt2 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151962222043 : Int) * (-151962222043 : Int) * (897849876304961453267289 : Int) = (23092516928246035093849 : Int) * 947549405733 * 947549405733 := rfl
  have hBridge6 : (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) = N3.frac (23092516928246035093849) (897849876304961453267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E0LogY ^ 2) = (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) := pow_two q11EdgeS000G022082E0LogY
  have hBridge8 : (q11EdgeS000G022082E0LogY ^ 2) = N3.frac (23092516928246035093849) (897849876304961453267289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082E0LogH4 = N3.frac (373488195989214455621660) (3292116213118191995313393) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9876348639354575985940179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23092516928246035093849 : Int) * (1 : Int) * (9876348639354575985940179 : Int) = (23092516928246035093849 : Int) * 897849876304961453267289 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH5) = N3.frac (23092516928246035093849) (9876348639354575985940179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9876348639354575985940179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3292116213118191995313393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9876348639354575985940179 + (23092516928246035093849 : Int) * 9) * (3292116213118191995313393 : Int) = (373488195989214455621660 : Int) * 9 * 9876348639354575985940179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH5)) = N3.frac (373488195989214455621660) (3292116213118191995313393) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3292116213118191995313393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3292116213118191995313393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (373488195989214455621660 : Int) * 3292116213118191995313393 = (373488195989214455621660 : Int) * 3292116213118191995313393 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH5)) = q11EdgeS000G022082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082E0LogY ^ 2) 4 1 q11EdgeS000G022082E0LogH5 q11EdgeS000G022082E0LogH4 q11EdgeS000G022082E0LogH5_exact hBridge32
theorem q11EdgeS000G022082E0LogH3_exact : hsum (q11EdgeS000G022082E0LogY ^ 2) 3 3 = q11EdgeS000G022082E0LogH3 := by
  have hBridge1 : q11EdgeS000G022082E0LogY = N3.frac (-151962222043) (947549405733) := rfl
  have hInt2 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151962222043 : Int) * (-151962222043 : Int) * (897849876304961453267289 : Int) = (23092516928246035093849 : Int) * 947549405733 * 947549405733 := rfl
  have hBridge6 : (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) = N3.frac (23092516928246035093849) (897849876304961453267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E0LogY ^ 2) = (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) := pow_two q11EdgeS000G022082E0LogY
  have hBridge8 : (q11EdgeS000G022082E0LogY ^ 2) = N3.frac (23092516928246035093849) (897849876304961453267289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082E0LogH3 = N3.frac (430885658878341979298595821011892276831644383851) (2955826134729726801013650428301157939875350501577) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082E0LogH4 = N3.frac (373488195989214455621660) (3292116213118191995313393) := rfl
  have hInt19 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3292116213118191995313393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2955826134729726801013650428301157939875350501577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23092516928246035093849 : Int) * (373488195989214455621660 : Int) * (2955826134729726801013650428301157939875350501577 : Int) = (8624782488381007725217188397441142563737169340 : Int) * 897849876304961453267289 * 3292116213118191995313393 := rfl
  have hBridge23 : ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH4) = N3.frac (8624782488381007725217188397441142563737169340) (2955826134729726801013650428301157939875350501577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2955826134729726801013650428301157939875350501577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2955826134729726801013650428301157939875350501577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2955826134729726801013650428301157939875350501577 + (8624782488381007725217188397441142563737169340 : Int) * 7) * (2955826134729726801013650428301157939875350501577 : Int) = (430885658878341979298595821011892276831644383851 : Int) * 7 * 2955826134729726801013650428301157939875350501577 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH4)) = N3.frac (430885658878341979298595821011892276831644383851) (2955826134729726801013650428301157939875350501577) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2955826134729726801013650428301157939875350501577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2955826134729726801013650428301157939875350501577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (430885658878341979298595821011892276831644383851 : Int) * 2955826134729726801013650428301157939875350501577 = (430885658878341979298595821011892276831644383851 : Int) * 2955826134729726801013650428301157939875350501577 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH4)) = q11EdgeS000G022082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082E0LogY ^ 2) 3 2 q11EdgeS000G022082E0LogH4 q11EdgeS000G022082E0LogH3 q11EdgeS000G022082E0LogH4_exact hBridge32
theorem q11EdgeS000G022082E0LogH2_exact : hsum (q11EdgeS000G022082E0LogY ^ 2) 2 4 = q11EdgeS000G022082E0LogH2 := by
  have hBridge1 : q11EdgeS000G022082E0LogY = N3.frac (-151962222043) (947549405733) := rfl
  have hInt2 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151962222043 : Int) * (-151962222043 : Int) * (897849876304961453267289 : Int) = (23092516928246035093849 : Int) * 947549405733 * 947549405733 := rfl
  have hBridge6 : (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) = N3.frac (23092516928246035093849) (897849876304961453267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E0LogY ^ 2) = (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) := pow_two q11EdgeS000G022082E0LogY
  have hBridge8 : (q11EdgeS000G022082E0LogY ^ 2) = N3.frac (23092516928246035093849) (897849876304961453267289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082E0LogH2 = N3.frac (2703639301304990328671824623774967335988748910867662483108952144422177248) (13269440647230287677282968853067401006692149797772544934442716357985073765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082E0LogH3 = N3.frac (430885658878341979298595821011892276831644383851) (2955826134729726801013650428301157939875350501577) := rfl
  have hInt19 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2955826134729726801013650428301157939875350501577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2653888129446057535456593770613480201338429959554508986888543271597014753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23092516928246035093849 : Int) * (430885658878341979298595821011892276831644383851 : Int) * (2653888129446057535456593770613480201338429959554508986888543271597014753 : Int) = (9950234371786558643046170632297426930063790262630699244081774565032499 : Int) * 897849876304961453267289 * 2955826134729726801013650428301157939875350501577 := rfl
  have hBridge23 : ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH3) = N3.frac (9950234371786558643046170632297426930063790262630699244081774565032499) (2653888129446057535456593770613480201338429959554508986888543271597014753) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2653888129446057535456593770613480201338429959554508986888543271597014753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13269440647230287677282968853067401006692149797772544934442716357985073765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2653888129446057535456593770613480201338429959554508986888543271597014753 + (9950234371786558643046170632297426930063790262630699244081774565032499 : Int) * 5) * (13269440647230287677282968853067401006692149797772544934442716357985073765 : Int) = (2703639301304990328671824623774967335988748910867662483108952144422177248 : Int) * 5 * 2653888129446057535456593770613480201338429959554508986888543271597014753 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH3)) = N3.frac (2703639301304990328671824623774967335988748910867662483108952144422177248) (13269440647230287677282968853067401006692149797772544934442716357985073765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13269440647230287677282968853067401006692149797772544934442716357985073765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13269440647230287677282968853067401006692149797772544934442716357985073765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2703639301304990328671824623774967335988748910867662483108952144422177248 : Int) * 13269440647230287677282968853067401006692149797772544934442716357985073765 = (2703639301304990328671824623774967335988748910867662483108952144422177248 : Int) * 13269440647230287677282968853067401006692149797772544934442716357985073765 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH3)) = q11EdgeS000G022082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082E0LogY ^ 2) 2 3 q11EdgeS000G022082E0LogH3 q11EdgeS000G022082E0LogH2 q11EdgeS000G022082E0LogH3_exact hBridge32
theorem q11EdgeS000G022082E0LogH1_exact : hsum (q11EdgeS000G022082E0LogY ^ 2) 1 5 = q11EdgeS000G022082E0LogH1 := by
  have hBridge1 : q11EdgeS000G022082E0LogY = N3.frac (-151962222043) (947549405733) := rfl
  have hInt2 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151962222043 : Int) * (-151962222043 : Int) * (897849876304961453267289 : Int) = (23092516928246035093849 : Int) * 947549405733 * 947549405733 := rfl
  have hBridge6 : (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) = N3.frac (23092516928246035093849) (897849876304961453267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E0LogY ^ 2) = (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) := pow_two q11EdgeS000G022082E0LogY
  have hBridge8 : (q11EdgeS000G022082E0LogY ^ 2) = N3.frac (23092516928246035093849) (897849876304961453267289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082E0LogH1 = N3.frac (4033755717583837251243702838120915424215562272982099233510454248382574122474987614423772901405247) (11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082E0LogH2 = N3.frac (2703639301304990328671824623774967335988748910867662483108952144422177248) (13269440647230287677282968853067401006692149797772544934442716357985073765) := rfl
  have hInt19 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13269440647230287677282968853067401006692149797772544934442716357985073765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23092516928246035093849 : Int) * (2703639301304990328671824623774967335988748910867662483108952144422177248 : Int) * (11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085 : Int) = (62433836333256771804960811964857474195799791046919960412477413338461996296201414325088592547552 : Int) * 897849876304961453267289 * 13269440647230287677282968853067401006692149797772544934442716357985073765 := rfl
  have hBridge23 : ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH2) = N3.frac (62433836333256771804960811964857474195799791046919960412477413338461996296201414325088592547552) (11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085 + (62433836333256771804960811964857474195799791046919960412477413338461996296201414325088592547552 : Int) * 3) * (11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085 : Int) = (4033755717583837251243702838120915424215562272982099233510454248382574122474987614423772901405247 : Int) * 3 * 11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH2)) = N3.frac (4033755717583837251243702838120915424215562272982099233510454248382574122474987614423772901405247) (11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4033755717583837251243702838120915424215562272982099233510454248382574122474987614423772901405247 : Int) * 11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085 = (4033755717583837251243702838120915424215562272982099233510454248382574122474987614423772901405247 : Int) * 11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH2)) = q11EdgeS000G022082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082E0LogY ^ 2) 1 4 q11EdgeS000G022082E0LogH2 q11EdgeS000G022082E0LogH1 q11EdgeS000G022082E0LogH2_exact hBridge32
theorem q11EdgeS000G022082E0LogH0_exact : hsum (q11EdgeS000G022082E0LogY ^ 2) 0 6 = q11EdgeS000G022082E0LogH0 := by
  have hBridge1 : q11EdgeS000G022082E0LogY = N3.frac (-151962222043) (947549405733) := rfl
  have hInt2 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151962222043 : Int) * (-151962222043 : Int) * (897849876304961453267289 : Int) = (23092516928246035093849 : Int) * 947549405733 * 947549405733 := rfl
  have hBridge6 : (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) = N3.frac (23092516928246035093849) (897849876304961453267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E0LogY ^ 2) = (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) := pow_two q11EdgeS000G022082E0LogY
  have hBridge8 : (q11EdgeS000G022082E0LogY ^ 2) = N3.frac (23092516928246035093849) (897849876304961453267289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082E0LogH0 = N3.frac (10790102151736775496521450513182945726658727409714306958094233806643688345286787104960218318860214963681997121952924342268) (10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082E0LogH1 = N3.frac (4033755717583837251243702838120915424215562272982099233510454248382574122474987614423772901405247) (11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085) := rfl
  have hInt19 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23092516928246035093849 : Int) * (4033755717583837251243702838120915424215562272982099233510454248382574122474987614423772901405247 : Int) * (10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565 : Int) = (93149572192713994450081876580344169764301519991083951101855444137757885120191824123350645089198206927375118969626025703 : Int) * 897849876304961453267289 * 11913965643751741438316226078468173850059287445805537819293930505132336378536358600296052926573085 := rfl
  have hBridge23 : ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH1) = N3.frac (93149572192713994450081876580344169764301519991083951101855444137757885120191824123350645089198206927375118969626025703) (10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565 + (93149572192713994450081876580344169764301519991083951101855444137757885120191824123350645089198206927375118969626025703 : Int) * 1) * (10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565 : Int) = (10790102151736775496521450513182945726658727409714306958094233806643688345286787104960218318860214963681997121952924342268 : Int) * 1 * 10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH1)) = N3.frac (10790102151736775496521450513182945726658727409714306958094233806643688345286787104960218318860214963681997121952924342268) (10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10790102151736775496521450513182945726658727409714306958094233806643688345286787104960218318860214963681997121952924342268 : Int) * 10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565 = (10790102151736775496521450513182945726658727409714306958094233806643688345286787104960218318860214963681997121952924342268 : Int) * 10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082E0LogY ^ 2) * q11EdgeS000G022082E0LogH1)) = q11EdgeS000G022082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082E0LogY ^ 2) 0 5 q11EdgeS000G022082E0LogH1 q11EdgeS000G022082E0LogH0 q11EdgeS000G022082E0LogH1_exact hBridge32
theorem q11EdgeS000G022082E0LogP0_exact : (q11EdgeS000G022082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G022082E0LogP0 := by
  have hBridge1 : q11EdgeS000G022082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G022082E0LogP1_exact : (q11EdgeS000G022082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G022082E0LogP1 := by
  have hBridge1 : q11EdgeS000G022082E0LogP1 = N3.frac (23092516928246035093849) (897849876304961453267289) := rfl
  have hBridge2 : q11EdgeS000G022082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082E0LogY = N3.frac (-151962222043) (947549405733) := rfl
  have hInt4 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151962222043 : Int) * (-151962222043 : Int) * (897849876304961453267289 : Int) = (23092516928246035093849 : Int) * 947549405733 * 947549405733 := rfl
  have hBridge8 : (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) = N3.frac (23092516928246035093849) (897849876304961453267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E0LogY ^ 2) = (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) := pow_two q11EdgeS000G022082E0LogY
  have hBridge10 : (q11EdgeS000G022082E0LogY ^ 2) = N3.frac (23092516928246035093849) (897849876304961453267289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23092516928246035093849 : Int) * (897849876304961453267289 : Int) = (23092516928246035093849 : Int) * 1 * 897849876304961453267289 := rfl
  have hBridge15 : (q11EdgeS000G022082E0LogP0 * (q11EdgeS000G022082E0LogY ^ 2)) = N3.frac (23092516928246035093849) (897849876304961453267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23092516928246035093849 : Int) * 897849876304961453267289 = (23092516928246035093849 : Int) * 897849876304961453267289 := rfl
  have hBridge19 : (q11EdgeS000G022082E0LogP0 * (q11EdgeS000G022082E0LogY ^ 2)) = q11EdgeS000G022082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E0LogY ^ 2) 0 q11EdgeS000G022082E0LogP0 q11EdgeS000G022082E0LogP1 q11EdgeS000G022082E0LogP0_exact hBridge19
theorem q11EdgeS000G022082E0LogP2_exact : (q11EdgeS000G022082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G022082E0LogP2 := by
  have hBridge1 : q11EdgeS000G022082E0LogP2 = N3.frac (533264338081329696323240735619149286237634801) (806134400380834582094631934991224892693277409521) := rfl
  have hBridge2 : q11EdgeS000G022082E0LogP1 = N3.frac (23092516928246035093849) (897849876304961453267289) := rfl
  have hBridge3 : q11EdgeS000G022082E0LogY = N3.frac (-151962222043) (947549405733) := rfl
  have hInt4 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151962222043 : Int) * (-151962222043 : Int) * (897849876304961453267289 : Int) = (23092516928246035093849 : Int) * 947549405733 * 947549405733 := rfl
  have hBridge8 : (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) = N3.frac (23092516928246035093849) (897849876304961453267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E0LogY ^ 2) = (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) := pow_two q11EdgeS000G022082E0LogY
  have hBridge10 : (q11EdgeS000G022082E0LogY ^ 2) = N3.frac (23092516928246035093849) (897849876304961453267289) := hBridge9.trans hBridge8
  have hInt11 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (806134400380834582094631934991224892693277409521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23092516928246035093849 : Int) * (23092516928246035093849 : Int) * (806134400380834582094631934991224892693277409521 : Int) = (533264338081329696323240735619149286237634801 : Int) * 897849876304961453267289 * 897849876304961453267289 := rfl
  have hBridge15 : (q11EdgeS000G022082E0LogP1 * (q11EdgeS000G022082E0LogY ^ 2)) = N3.frac (533264338081329696323240735619149286237634801) (806134400380834582094631934991224892693277409521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (806134400380834582094631934991224892693277409521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (806134400380834582094631934991224892693277409521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (533264338081329696323240735619149286237634801 : Int) * 806134400380834582094631934991224892693277409521 = (533264338081329696323240735619149286237634801 : Int) * 806134400380834582094631934991224892693277409521 := rfl
  have hBridge19 : (q11EdgeS000G022082E0LogP1 * (q11EdgeS000G022082E0LogY ^ 2)) = q11EdgeS000G022082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E0LogY ^ 2) 1 q11EdgeS000G022082E0LogP1 q11EdgeS000G022082E0LogP2 q11EdgeS000G022082E0LogP1_exact hBridge19
theorem q11EdgeS000G022082E0LogP3_exact : (q11EdgeS000G022082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G022082E0LogP3 := by
  have hBridge1 : q11EdgeS000G022082E0LogP3 = N3.frac (12314415754373022794559700863533976658029576264535429170379823439049) (723787671667106600579071028349130964001389988969411541878693619526458569) := rfl
  have hBridge2 : q11EdgeS000G022082E0LogP2 = N3.frac (533264338081329696323240735619149286237634801) (806134400380834582094631934991224892693277409521) := rfl
  have hBridge3 : q11EdgeS000G022082E0LogY = N3.frac (-151962222043) (947549405733) := rfl
  have hInt4 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151962222043 : Int) * (-151962222043 : Int) * (897849876304961453267289 : Int) = (23092516928246035093849 : Int) * 947549405733 * 947549405733 := rfl
  have hBridge8 : (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) = N3.frac (23092516928246035093849) (897849876304961453267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E0LogY ^ 2) = (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) := pow_two q11EdgeS000G022082E0LogY
  have hBridge10 : (q11EdgeS000G022082E0LogY ^ 2) = N3.frac (23092516928246035093849) (897849876304961453267289) := hBridge9.trans hBridge8
  have hInt11 : (806134400380834582094631934991224892693277409521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (723787671667106600579071028349130964001389988969411541878693619526458569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (533264338081329696323240735619149286237634801 : Int) * (23092516928246035093849 : Int) * (723787671667106600579071028349130964001389988969411541878693619526458569 : Int) = (12314415754373022794559700863533976658029576264535429170379823439049 : Int) * 806134400380834582094631934991224892693277409521 * 897849876304961453267289 := rfl
  have hBridge15 : (q11EdgeS000G022082E0LogP2 * (q11EdgeS000G022082E0LogY ^ 2)) = N3.frac (12314415754373022794559700863533976658029576264535429170379823439049) (723787671667106600579071028349130964001389988969411541878693619526458569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (723787671667106600579071028349130964001389988969411541878693619526458569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (723787671667106600579071028349130964001389988969411541878693619526458569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12314415754373022794559700863533976658029576264535429170379823439049 : Int) * 723787671667106600579071028349130964001389988969411541878693619526458569 = (12314415754373022794559700863533976658029576264535429170379823439049 : Int) * 723787671667106600579071028349130964001389988969411541878693619526458569 := rfl
  have hBridge19 : (q11EdgeS000G022082E0LogP2 * (q11EdgeS000G022082E0LogY ^ 2)) = q11EdgeS000G022082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E0LogY ^ 2) 2 q11EdgeS000G022082E0LogP2 q11EdgeS000G022082E0LogP3 q11EdgeS000G022082E0LogP2_exact hBridge19
theorem q11EdgeS000G022082E0LogP4_exact : (q11EdgeS000G022082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G022082E0LogP4 := by
  have hBridge1 : q11EdgeS000G022082E0LogP4 = N3.frac (284370854269318697345722529293187886127297805302309886348403746122210100792274470646309601) (649852671477367714817248695189173119094142951589392971961487118461763802465619560016148341449441) := rfl
  have hBridge2 : q11EdgeS000G022082E0LogP3 = N3.frac (12314415754373022794559700863533976658029576264535429170379823439049) (723787671667106600579071028349130964001389988969411541878693619526458569) := rfl
  have hBridge3 : q11EdgeS000G022082E0LogY = N3.frac (-151962222043) (947549405733) := rfl
  have hInt4 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151962222043 : Int) * (-151962222043 : Int) * (897849876304961453267289 : Int) = (23092516928246035093849 : Int) * 947549405733 * 947549405733 := rfl
  have hBridge8 : (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) = N3.frac (23092516928246035093849) (897849876304961453267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E0LogY ^ 2) = (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) := pow_two q11EdgeS000G022082E0LogY
  have hBridge10 : (q11EdgeS000G022082E0LogY ^ 2) = N3.frac (23092516928246035093849) (897849876304961453267289) := hBridge9.trans hBridge8
  have hInt11 : (723787671667106600579071028349130964001389988969411541878693619526458569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (649852671477367714817248695189173119094142951589392971961487118461763802465619560016148341449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12314415754373022794559700863533976658029576264535429170379823439049 : Int) * (23092516928246035093849 : Int) * (649852671477367714817248695189173119094142951589392971961487118461763802465619560016148341449441 : Int) = (284370854269318697345722529293187886127297805302309886348403746122210100792274470646309601 : Int) * 723787671667106600579071028349130964001389988969411541878693619526458569 * 897849876304961453267289 := rfl
  have hBridge15 : (q11EdgeS000G022082E0LogP3 * (q11EdgeS000G022082E0LogY ^ 2)) = N3.frac (284370854269318697345722529293187886127297805302309886348403746122210100792274470646309601) (649852671477367714817248695189173119094142951589392971961487118461763802465619560016148341449441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (649852671477367714817248695189173119094142951589392971961487118461763802465619560016148341449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (649852671477367714817248695189173119094142951589392971961487118461763802465619560016148341449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (284370854269318697345722529293187886127297805302309886348403746122210100792274470646309601 : Int) * 649852671477367714817248695189173119094142951589392971961487118461763802465619560016148341449441 = (284370854269318697345722529293187886127297805302309886348403746122210100792274470646309601 : Int) * 649852671477367714817248695189173119094142951589392971961487118461763802465619560016148341449441 := rfl
  have hBridge19 : (q11EdgeS000G022082E0LogP3 * (q11EdgeS000G022082E0LogY ^ 2)) = q11EdgeS000G022082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E0LogY ^ 2) 3 q11EdgeS000G022082E0LogP3 q11EdgeS000G022082E0LogP4 q11EdgeS000G022082E0LogP3_exact hBridge19
theorem q11EdgeS000G022082E0LogP5_exact : (q11EdgeS000G022082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G022082E0LogP5 := by
  have hBridge1 : q11EdgeS000G022082E0LogP5 = N3.frac (6566838766114028299301078304116662405172524065040558848690595155809961148906705556993866560461057306367544744249) (583470140702403354658438289269232812194241412166721254926857001591232570554541560772920054932964550368433927435452635449) := rfl
  have hBridge2 : q11EdgeS000G022082E0LogP4 = N3.frac (284370854269318697345722529293187886127297805302309886348403746122210100792274470646309601) (649852671477367714817248695189173119094142951589392971961487118461763802465619560016148341449441) := rfl
  have hBridge3 : q11EdgeS000G022082E0LogY = N3.frac (-151962222043) (947549405733) := rfl
  have hInt4 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151962222043 : Int) * (-151962222043 : Int) * (897849876304961453267289 : Int) = (23092516928246035093849 : Int) * 947549405733 * 947549405733 := rfl
  have hBridge8 : (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) = N3.frac (23092516928246035093849) (897849876304961453267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E0LogY ^ 2) = (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) := pow_two q11EdgeS000G022082E0LogY
  have hBridge10 : (q11EdgeS000G022082E0LogY ^ 2) = N3.frac (23092516928246035093849) (897849876304961453267289) := hBridge9.trans hBridge8
  have hInt11 : (649852671477367714817248695189173119094142951589392971961487118461763802465619560016148341449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (583470140702403354658438289269232812194241412166721254926857001591232570554541560772920054932964550368433927435452635449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (284370854269318697345722529293187886127297805302309886348403746122210100792274470646309601 : Int) * (23092516928246035093849 : Int) * (583470140702403354658438289269232812194241412166721254926857001591232570554541560772920054932964550368433927435452635449 : Int) = (6566838766114028299301078304116662405172524065040558848690595155809961148906705556993866560461057306367544744249 : Int) * 649852671477367714817248695189173119094142951589392971961487118461763802465619560016148341449441 * 897849876304961453267289 := rfl
  have hBridge15 : (q11EdgeS000G022082E0LogP4 * (q11EdgeS000G022082E0LogY ^ 2)) = N3.frac (6566838766114028299301078304116662405172524065040558848690595155809961148906705556993866560461057306367544744249) (583470140702403354658438289269232812194241412166721254926857001591232570554541560772920054932964550368433927435452635449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (583470140702403354658438289269232812194241412166721254926857001591232570554541560772920054932964550368433927435452635449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (583470140702403354658438289269232812194241412166721254926857001591232570554541560772920054932964550368433927435452635449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6566838766114028299301078304116662405172524065040558848690595155809961148906705556993866560461057306367544744249 : Int) * 583470140702403354658438289269232812194241412166721254926857001591232570554541560772920054932964550368433927435452635449 = (6566838766114028299301078304116662405172524065040558848690595155809961148906705556993866560461057306367544744249 : Int) * 583470140702403354658438289269232812194241412166721254926857001591232570554541560772920054932964550368433927435452635449 := rfl
  have hBridge19 : (q11EdgeS000G022082E0LogP4 * (q11EdgeS000G022082E0LogY ^ 2)) = q11EdgeS000G022082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E0LogY ^ 2) 4 q11EdgeS000G022082E0LogP4 q11EdgeS000G022082E0LogP5 q11EdgeS000G022082E0LogP4_exact hBridge19
theorem q11EdgeS000G022082E0LogP6_exact : (q11EdgeS000G022082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G022082E0LogP6 := by
  have hBridge1 : q11EdgeS000G022082E0LogP6 = N3.frac (151644835371550504071993317620121541339967947530337750241346224146265323352073795336472837505080497109591028263449369163511009418024401) (523868593657291306928737358440949160713409798330471518488364732913528443596186669452369708152625772103323871502940604290398389773501046873527761) := rfl
  have hBridge2 : q11EdgeS000G022082E0LogP5 = N3.frac (6566838766114028299301078304116662405172524065040558848690595155809961148906705556993866560461057306367544744249) (583470140702403354658438289269232812194241412166721254926857001591232570554541560772920054932964550368433927435452635449) := rfl
  have hBridge3 : q11EdgeS000G022082E0LogY = N3.frac (-151962222043) (947549405733) := rfl
  have hInt4 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151962222043 : Int) * (-151962222043 : Int) * (897849876304961453267289 : Int) = (23092516928246035093849 : Int) * 947549405733 * 947549405733 := rfl
  have hBridge8 : (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) = N3.frac (23092516928246035093849) (897849876304961453267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E0LogY ^ 2) = (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) := pow_two q11EdgeS000G022082E0LogY
  have hBridge10 : (q11EdgeS000G022082E0LogY ^ 2) = N3.frac (23092516928246035093849) (897849876304961453267289) := hBridge9.trans hBridge8
  have hInt11 : (583470140702403354658438289269232812194241412166721254926857001591232570554541560772920054932964550368433927435452635449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (523868593657291306928737358440949160713409798330471518488364732913528443596186669452369708152625772103323871502940604290398389773501046873527761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6566838766114028299301078304116662405172524065040558848690595155809961148906705556993866560461057306367544744249 : Int) * (23092516928246035093849 : Int) * (523868593657291306928737358440949160713409798330471518488364732913528443596186669452369708152625772103323871502940604290398389773501046873527761 : Int) = (151644835371550504071993317620121541339967947530337750241346224146265323352073795336472837505080497109591028263449369163511009418024401 : Int) * 583470140702403354658438289269232812194241412166721254926857001591232570554541560772920054932964550368433927435452635449 * 897849876304961453267289 := rfl
  have hBridge15 : (q11EdgeS000G022082E0LogP5 * (q11EdgeS000G022082E0LogY ^ 2)) = N3.frac (151644835371550504071993317620121541339967947530337750241346224146265323352073795336472837505080497109591028263449369163511009418024401) (523868593657291306928737358440949160713409798330471518488364732913528443596186669452369708152625772103323871502940604290398389773501046873527761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (523868593657291306928737358440949160713409798330471518488364732913528443596186669452369708152625772103323871502940604290398389773501046873527761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (523868593657291306928737358440949160713409798330471518488364732913528443596186669452369708152625772103323871502940604290398389773501046873527761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151644835371550504071993317620121541339967947530337750241346224146265323352073795336472837505080497109591028263449369163511009418024401 : Int) * 523868593657291306928737358440949160713409798330471518488364732913528443596186669452369708152625772103323871502940604290398389773501046873527761 = (151644835371550504071993317620121541339967947530337750241346224146265323352073795336472837505080497109591028263449369163511009418024401 : Int) * 523868593657291306928737358440949160713409798330471518488364732913528443596186669452369708152625772103323871502940604290398389773501046873527761 := rfl
  have hBridge19 : (q11EdgeS000G022082E0LogP5 * (q11EdgeS000G022082E0LogY ^ 2)) = q11EdgeS000G022082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E0LogY ^ 2) 5 q11EdgeS000G022082E0LogP5 q11EdgeS000G022082E0LogP6 q11EdgeS000G022082E0LogP5_exact hBridge19
def q11EdgeS000G022082E0LogPositive : QI := ⟨((1930633120325 : Rat) / 1099511627776), ((1930633120537 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082E0LogPositive_exact : logPos q11EdgeS000G022082E0LogArgument q11EdgeS000G022082E0LogK = q11EdgeS000G022082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G022082E0LogArgument q11EdgeS000G022082E0LogK q11EdgeS000G022082E0LogDown q11EdgeS000G022082E0LogUp q11EdgeS000G022082E0LogY q11EdgeS000G022082E0LogH0 q11EdgeS000G022082E0LogP6 q11EdgeS000G022082E0LogPositive
    q11EdgeS000G022082E0LogDown_exact q11EdgeS000G022082E0LogUp_exact q11EdgeS000G022082E0LogY_exact q11EdgeS000G022082E0LogH0_exact q11EdgeS000G022082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082E0LogDown = N3.frac (397793591845) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G022082E0LogUp = N3.frac (795587183691) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082E0LogY = N3.frac (-151962222043) (947549405733) := rfl
  have hBridge7 : q11EdgeS000G022082E0LogH0 = N3.frac (10790102151736775496521450513182945726658727409714306958094233806643688345286787104960218318860214963681997121952924342268) (10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565) := rfl
  have hBridge8 : q11EdgeS000G022082E0LogP6 = N3.frac (151644835371550504071993317620121541339967947530337750241346224146265323352073795336472837505080497109591028263449369163511009418024401) (523868593657291306928737358440949160713409798330471518488364732913528443596186669452369708152625772103323871502940604290398389773501046873527761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (397793591845 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397793591844 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G022082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (947549405733 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947549405732 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-151962222043 : Int) * 1 < (0 : Int) * 947549405733 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151962222042 rfl
  have hBridge16 : q11EdgeS000G022082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G022082E0LogY) = N3.frac (151962222043) (947549405733) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-151962222043) (947549405733))
  have hInt18 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10135891059901056888376928700166769537317093840827449752125061421052782056219080586534896207198885038982027092627870472985425059867145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-151962222043 : Int) * (10790102151736775496521450513182945726658727409714306958094233806643688345286787104960218318860214963681997121952924342268 : Int) * (10135891059901056888376928700166769537317093840827449752125061421052782056219080586534896207198885038982027092627870472985425059867145 : Int) = (-1639687899048875956091234236996743097195331519118815749159775853843145296910961994558033842852392160989754827487897238692909546213524 : Int) * 947549405733 * 10696952579544061502071368636602601556894425889723223006992378362505930460166595280836867673771016756754622002983298316565 := rfl
  have hBridge22 : (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogH0) = N3.frac (-1639687899048875956091234236996743097195331519118815749159775853843145296910961994558033842852392160989754827487897238692909546213524) (10135891059901056888376928700166769537317093840827449752125061421052782056219080586534896207198885038982027092627870472985425059867145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10135891059901056888376928700166769537317093840827449752125061421052782056219080586534896207198885038982027092627870472985425059867145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10135891059901056888376928700166769537317093840827449752125061421052782056219080586534896207198885038982027092627870472985425059867145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1639687899048875956091234236996743097195331519118815749159775853843145296910961994558033842852392160989754827487897238692909546213524 : Int) * (10135891059901056888376928700166769537317093840827449752125061421052782056219080586534896207198885038982027092627870472985425059867145 : Int) = (-3279375798097751912182468473993486194390663038237631498319551707686290593821923989116067685704784321979509654975794477385819092427048 : Int) * 1 * 10135891059901056888376928700166769537317093840827449752125061421052782056219080586534896207198885038982027092627870472985425059867145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogH0)) = N3.frac (-3279375798097751912182468473993486194390663038237631498319551707686290593821923989116067685704784321979509654975794477385819092427048) (10135891059901056888376928700166769537317093840827449752125061421052782056219080586534896207198885038982027092627870472985425059867145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (523868593657291306928737358440949160713409798330471518488364732913528443596186669452369708152625772103323871502940604290398389773501046873527761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (496391374602148830942791989370757588606456564732137662889332125147169142405759088064529421508631195620044823916644223157362904387701021435864607544828053813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151962222043 : Int) * (151644835371550504071993317620121541339967947530337750241346224146265323352073795336472837505080497109591028263449369163511009418024401 : Int) * (496391374602148830942791989370757588606456564732137662889332125147169142405759088064529421508631195620044823916644223157362904387701021435864607544828053813 : Int) = (23044286144405738104976824189801133989751612993108158680960531752954419176419031151442823229385300642356491541890981737913737186656888231154071243 : Int) * 947549405733 * 523868593657291306928737358440949160713409798330471518488364732913528443596186669452369708152625772103323871502940604290398389773501046873527761 := rfl
  have hBridge32 : ((-q11EdgeS000G022082E0LogY) * q11EdgeS000G022082E0LogP6) = N3.frac (23044286144405738104976824189801133989751612993108158680960531752954419176419031151442823229385300642356491541890981737913737186656888231154071243) (496391374602148830942791989370757588606456564732137662889332125147169142405759088064529421508631195620044823916644223157362904387701021435864607544828053813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (947549405733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-151962222043 : Int) * (-151962222043 : Int) * (897849876304961453267289 : Int) = (23092516928246035093849 : Int) * 947549405733 * 947549405733 := rfl
  have hBridge37 : (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) = N3.frac (23092516928246035093849) (897849876304961453267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G022082E0LogY ^ 2) = (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogY) := pow_two q11EdgeS000G022082E0LogY
  have hBridge39 : (q11EdgeS000G022082E0LogY ^ 2) = N3.frac (23092516928246035093849) (897849876304961453267289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 897849876304961453267289 - (23092516928246035093849 : Int) * 1) * (897849876304961453267289 : Int) = (874757359376715418173440 : Int) * 1 * 897849876304961453267289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G022082E0LogY ^ 2)) = N3.frac (874757359376715418173440) (897849876304961453267289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (496391374602148830942791989370757588606456564732137662889332125147169142405759088064529421508631195620044823916644223157362904387701021435864607544828053813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (897849876304961453267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (483624289008496678045986467785370155831896475825875623630123908439553840960923776610416458006067058053891911970049432541299290553876760831282200483180052480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (874757359376715418173440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (23044286144405738104976824189801133989751612993108158680960531752954419176419031151442823229385300642356491541890981737913737186656888231154071243 : Int) * 897849876304961453267289 * (483624289008496678045986467785370155831896475825875623630123908439553840960923776610416458006067058053891911970049432541299290553876760831282200483180052480 : Int) = (23044286144405738104976824189801133989751612993108158680960531752954419176419031151442823229385300642356491541890981737913737186656888231154071243 : Int) * 496391374602148830942791989370757588606456564732137662889332125147169142405759088064529421508631195620044823916644223157362904387701021435864607544828053813 * (874757359376715418173440 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G022082E0LogY) * q11EdgeS000G022082E0LogP6) / ((1 : Rat) - (q11EdgeS000G022082E0LogY ^ 2))) = N3.frac (23044286144405738104976824189801133989751612993108158680960531752954419176419031151442823229385300642356491541890981737913737186656888231154071243) (483624289008496678045986467785370155831896475825875623630123908439553840960923776610416458006067058053891911970049432541299290553876760831282200483180052480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (483624289008496678045986467785370155831896475825875623630123908439553840960923776610416458006067058053891911970049432541299290553876760831282200483180052480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (241812144504248339022993233892685077915948237912937811815061954219776920480461888305208229003033529026945955985024716270649645276938380415641100241590026240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (23044286144405738104976824189801133989751612993108158680960531752954419176419031151442823229385300642356491541890981737913737186656888231154071243 : Int) * (241812144504248339022993233892685077915948237912937811815061954219776920480461888305208229003033529026945955985024716270649645276938380415641100241590026240 : Int) = (23044286144405738104976824189801133989751612993108158680960531752954419176419031151442823229385300642356491541890981737913737186656888231154071243 : Int) * 1 * 483624289008496678045986467785370155831896475825875623630123908439553840960923776610416458006067058053891911970049432541299290553876760831282200483180052480 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G022082E0LogY) * q11EdgeS000G022082E0LogP6) / ((1 : Rat) - (q11EdgeS000G022082E0LogY ^ 2)))) = N3.frac (23044286144405738104976824189801133989751612993108158680960531752954419176419031151442823229385300642356491541890981737913737186656888231154071243) (241812144504248339022993233892685077915948237912937811815061954219776920480461888305208229003033529026945955985024716270649645276938380415641100241590026240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G022082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G022082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G022082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G022082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795587183691 : Int) * 549755813888 - (397793591845 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G022082E0LogUp - q11EdgeS000G022082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795587183690 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (397793591845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (795587183690 : Int) = (1 : Int) * 1099511627776 * (397793591845 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G022082E0LogUp - q11EdgeS000G022082E0LogDown) / q11EdgeS000G022082E0LogDown) = N3.frac (1) (795587183690) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10135891059901056888376928700166769537317093840827449752125061421052782056219080586534896207198885038982027092627870472985425059867145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (241812144504248339022993233892685077915948237912937811815061954219776920480461888305208229003033529026945955985024716270649645276938380415641100241590026240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3279375798097751912182468473993486194390663038237631498319551707686290593821923989116067685704784321979509654975794477385819092427048 : Int) * 241812144504248339022993233892685077915948237912937811815061954219776920480461888305208229003033529026945955985024716270649645276938380415641100241590026240 - (23044286144405738104976824189801133989751612993108158680960531752954419176419031151442823229385300642356491541890981737913737186656888231154071243 : Int) * 10135891059901056888376928700166769537317093840827449752125061421052782056219080586534896207198885038982027092627870472985425059867145) * (2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640 : Int) = (-860597434317856581088319880142193314600615261901529144280343721625851025250620341076645542744547227293717131395308170724252604416877185897245116107678145209 : Int) * 10135891059901056888376928700166769537317093840827449752125061421052782056219080586534896207198885038982027092627870472985425059867145 * 241812144504248339022993233892685077915948237912937811815061954219776920480461888305208229003033529026945955985024716270649645276938380415641100241590026240 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082E0LogY) * q11EdgeS000G022082E0LogP6) / ((1 : Rat) - (q11EdgeS000G022082E0LogY ^ 2))))) = N3.frac (-860597434317856581088319880142193314600615261901529144280343721625851025250620341076645542744547227293717131395308170724252604416877185897245116107678145209) (2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G022082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (253671034769700215268414075166658006389182149605018227573936605111841785934932782302598049071633226327553321441199481866564378552086084801869592920064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-860597434317856581088319880142193314600615261901529144280343721625851025250620341076645542744547227293717131395308170724252604416877185897245116107678145209 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640) * (253671034769700215268414075166658006389182149605018227573936605111841785934932782302598049071633226327553321441199481866564378552086084801869592920064000000000000000000000 : Int) = (445421120633619228214120411611548148202539347490442218303570712737546964229736736640054563897713256255024219963464852525285541433152118392173140880571255511778607228812439 : Int) * 2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082E0LogY) * q11EdgeS000G022082E0LogP6) / ((1 : Rat) - (q11EdgeS000G022082E0LogY ^ 2))))) + ((q11EdgeS000G022082E0LogK : Rat) * L2.lo)) = N3.frac (445421120633619228214120411611548148202539347490442218303570712737546964229736736640054563897713256255024219963464852525285541433152118392173140880571255511778607228812439) (253671034769700215268414075166658006389182149605018227573936605111841785934932782302598049071633226327553321441199481866564378552086084801869592920064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10135891059901056888376928700166769537317093840827449752125061421052782056219080586534896207198885038982027092627870472985425059867145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (241812144504248339022993233892685077915948237912937811815061954219776920480461888305208229003033529026945955985024716270649645276938380415641100241590026240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3279375798097751912182468473993486194390663038237631498319551707686290593821923989116067685704784321979509654975794477385819092427048 : Int) * 241812144504248339022993233892685077915948237912937811815061954219776920480461888305208229003033529026945955985024716270649645276938380415641100241590026240 + (23044286144405738104976824189801133989751612993108158680960531752954419176419031151442823229385300642356491541890981737913737186656888231154071243 : Int) * 10135891059901056888376928700166769537317093840827449752125061421052782056219080586534896207198885038982027092627870472985425059867145) * (2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640 : Int) = (-860597433810882285911393641832703182424990314126993658431964230644719326685623119195426857412805116247240517263465356802651006182774967790793575022288577863 : Int) * 10135891059901056888376928700166769537317093840827449752125061421052782056219080586534896207198885038982027092627870472985425059867145 * 241812144504248339022993233892685077915948237912937811815061954219776920480461888305208229003033529026945955985024716270649645276938380415641100241590026240 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082E0LogY) * q11EdgeS000G022082E0LogP6) / ((1 : Rat) - (q11EdgeS000G022082E0LogY ^ 2))))) = N3.frac (-860597433810882285911393641832703182424990314126993658431964230644719326685623119195426857412805116247240517263465356802651006182774967790793575022288577863) (2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795587183690 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-860597433810882285911393641832703182424990314126993658431964230644719326685623119195426857412805116247240517263465356802651006182774967790793575022288577863 : Int) * 795587183690 + (1 : Int) * 2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640) * (2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640 : Int) = (-860597433807538926887924036738450554102061157142001967964524850707608764486167401961152815720873784880379180865890330255863985404821960268224238967513032007 : Int) * 2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640 * 795587183690 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082E0LogY) * q11EdgeS000G022082E0LogP6) / ((1 : Rat) - (q11EdgeS000G022082E0LogY ^ 2))))) + ((q11EdgeS000G022082E0LogUp - q11EdgeS000G022082E0LogDown) / q11EdgeS000G022082E0LogDown)) = N3.frac (-860597433807538926887924036738450554102061157142001967964524850707608764486167401961152815720873784880379180865890330255863985404821960268224238967513032007) (2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G022082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (253671034769700215268414075166658006389182149605018227573936605111841785934932782302598049071633226327553321441199481866564378552086084801869592920064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-860597433807538926887924036738450554102061157142001967964524850707608764486167401961152815720873784880379180865890330255863985404821960268224238967513032007 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640) * (253671034769700215268414075166658006389182149605018227573936605111841785934932782302598049071633226327553321441199481866564378552086084801869592920064000000000000000000000 : Int) = (445421120682286912216841782706479078882462679845749395264234046894476858539195467681461707051812595237359293633520046133214564752354640790735793033043186946001415714603881 : Int) * 2659933589546731729252925572819535857075430617042315929965681496417546125285080771357290519033368819296405515835271878977146098046322184572052102657490288640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082E0LogY) * q11EdgeS000G022082E0LogP6) / ((1 : Rat) - (q11EdgeS000G022082E0LogY ^ 2))))) + ((q11EdgeS000G022082E0LogUp - q11EdgeS000G022082E0LogDown) / q11EdgeS000G022082E0LogDown)) + ((q11EdgeS000G022082E0LogK : Rat) * L2.hi)) = N3.frac (445421120682286912216841782706479078882462679845749395264234046894476858539195467681461707051812595237359293633520046133214564752354640790735793033043186946001415714603881) (253671034769700215268414075166658006389182149605018227573936605111841785934932782302598049071633226327553321441199481866564378552086084801869592920064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (253671034769700215268414075166658006389182149605018227573936605111841785934932782302598049071633226327553321441199481866564378552086084801869592920064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930633120325 : Int) * 253671034769700215268414075166658006389182149605018227573936605111841785934932782302598049071633226327553321441199481866564378552086084801869592920064000000000000000000000 ≤ (445421120633619228214120411611548148202539347490442218303570712737546964229736736640054563897713256255024219963464852525285541433152118392173140880571255511778607228812439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182843755397885885926394552282006679177717069461193104368306926205110411053804719207780360343884373493233562222048408854114144954906494622782541810908375085725292286705664 rfl
  have hInt115 : (445421120633619228214120411611548148202539347490442218303570712737546964229736736640054563897713256255024219963464852525285541433152118392173140880571255511778607228812439 : Int) * 1099511627776 < ((1930633120325 : Int)+1) * 253671034769700215268414075166658006389182149605018227573936605111841785934932782302598049071633226327553321441199481866564378552086084801869592920064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70827279371814329342019522884651327211465080143825123205629678906731374881128063094817688727748852834319759219151073012450233597179590179087051109155624914274707713294335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082E0LogY) * q11EdgeS000G022082E0LogP6) / ((1 : Rat) - (q11EdgeS000G022082E0LogY ^ 2))))) + ((q11EdgeS000G022082E0LogK : Rat) * L2.lo))) = N3.frac (1930633120325) 1099511627776 := root129_rdn_cert (1930633120325 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (253671034769700215268414075166658006389182149605018227573936605111841785934932782302598049071633226327553321441199481866564378552086084801869592920064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930633120537 : Int)-1) * 253671034769700215268414075166658006389182149605018227573936605111841785934932782302598049071633226327553321441199481866564378552086084801869592920064000000000000000000000 < (445421120682286912216841782706479078882462679845749395264234046894476858539195467681461707051812595237359293633520046133214564752354640790735793033043186946001415714603881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168939876911310410661087706290288931926325635316573945873091970515102419615935280277211017902121778798747009745828504979258111113464112312381909070386806764579453356998655 rfl
  have hInt119 : (445421120682286912216841782706479078882462679845749395264234046894476858539195467681461707051812595237359293633520046133214564752354640790735793033043186946001415714603881 : Int) * 1099511627776 ≤ (1930633120537 : Int) * 253671034769700215268414075166658006389182149605018227573936605111841785934932782302598049071633226327553321441199481866564378552086084801869592920064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84731157858389804607326368876369074462856514288444281700844634596739366318997502025387031169511447528806311695370976887306267438621972489487683849677193235420546643001344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082E0LogY) * q11EdgeS000G022082E0LogP6) / ((1 : Rat) - (q11EdgeS000G022082E0LogY ^ 2))))) + ((q11EdgeS000G022082E0LogUp - q11EdgeS000G022082E0LogDown) / q11EdgeS000G022082E0LogDown)) + ((q11EdgeS000G022082E0LogK : Rat) * L2.hi))) = N3.frac (1930633120537) 1099511627776 := root129_rup_cert (1930633120537 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G022082E0LogPositive.lo = N3.frac (1930633120325) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G022082E0LogPositive.hi = N3.frac (1930633120537) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930633120325 : Int) * 1099511627776 = (1930633120325 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082E0LogY) * q11EdgeS000G022082E0LogP6) / ((1 : Rat) - (q11EdgeS000G022082E0LogY ^ 2))))) + ((q11EdgeS000G022082E0LogK : Rat) * L2.lo))) = q11EdgeS000G022082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930633120537 : Int) * 1099511627776 = (1930633120537 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G022082E0LogY * q11EdgeS000G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082E0LogY) * q11EdgeS000G022082E0LogP6) / ((1 : Rat) - (q11EdgeS000G022082E0LogY ^ 2))))) + ((q11EdgeS000G022082E0LogUp - q11EdgeS000G022082E0LogDown) / q11EdgeS000G022082E0LogDown)) + ((q11EdgeS000G022082E0LogK : Rat) * L2.hi))) = q11EdgeS000G022082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G022082E0LogValue : QI := ⟨((1930633120325 : Rat) / 1099511627776), ((1930633120537 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082E0LogValue_exact : logI q11EdgeS000G022082E0LogArgument = q11EdgeS000G022082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G022082E0LogArgument q11EdgeS000G022082E0LogK q11EdgeS000G022082E0LogPositive q11EdgeS000G022082E0LogValue q11EdgeS000G022082E0LogK_exact q11EdgeS000G022082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082E0LogArgument = N3.frac (144802692762556196522639147278218052347712081) (25014895867080067763764659912750702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25014895867080067763764659912750702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25014895867080067763764659912750702024999999 rfl
  have hInt7 : (0 : Int) * 25014895867080067763764659912750702025000000 < (144802692762556196522639147278218052347712081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144802692762556196522639147278218052347712080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G022082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082E0LogPositive.lo = N3.frac (1930633120325) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G022082E0LogPositive.hi = N3.frac (1930633120537) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G022082E0LogValue.lo = N3.frac (1930633120325) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G022082E0LogValue.hi = N3.frac (1930633120537) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1930633120325 : Int) * 1099511627776 = (1930633120325 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G022082E0LogPositive.lo = q11EdgeS000G022082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1930633120537 : Int) * 1099511627776 = (1930633120537 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G022082E0LogPositive.hi = q11EdgeS000G022082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G022082E0AtanMagnitude : Rat := ((12031776297393938047241 : Rat) / 197615515650000000000)
def q11EdgeS000G022082E0AtanReduced : Rat := ((197615515650000000000 : Rat) / 12031776297393938047241)
def q11EdgeS000G022082E0AtanRatio : Rat := ((197615515650000000000 : Rat) / 12031776297393938047241)
def q11EdgeS000G022082E0AtanDown : Rat := ((18058892711 : Rat) / 1099511627776)
def q11EdgeS000G022082E0AtanUp : Rat := ((2257361589 : Rat) / 137438953472)
def q11EdgeS000G022082E0AtanIndex : Nat := 0
theorem q11EdgeS000G022082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G022082E0AtanArgument = q11EdgeS000G022082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G022082E0AtanArgument = N3.frac (12031776297393938047241) (197615515650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt5 : (0 : Int) * 197615515650000000000 ≤ (12031776297393938047241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031776297393938047241 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G022082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G022082E0AtanMagnitude = N3.frac (12031776297393938047241) (197615515650000000000) := rfl
  have hInt8 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031776297393938047241 : Int) * 197615515650000000000 = (12031776297393938047241 : Int) * 197615515650000000000 := rfl
  have hBridge11 : q11EdgeS000G022082E0AtanArgument = q11EdgeS000G022082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G022082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G022082E0AtanMagnitude = q11EdgeS000G022082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G022082E0AtanMagnitude = N3.frac (12031776297393938047241) (197615515650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt5 : (1 : Int) * 197615515650000000000 < (12031776297393938047241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11834160781743938047240 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G022082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (197615515650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12031776297393938047241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031776297393938047241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 197615515650000000000 * (12031776297393938047241 : Int) = (197615515650000000000 : Int) * 1 * (12031776297393938047241 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G022082E0AtanMagnitude) = N3.frac (197615515650000000000) (12031776297393938047241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G022082E0AtanReduced = N3.frac (197615515650000000000) (12031776297393938047241) := rfl
  have hInt14 : (12031776297393938047241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12031776297393938047241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (197615515650000000000 : Int) * 12031776297393938047241 = (197615515650000000000 : Int) * 12031776297393938047241 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G022082E0AtanMagnitude) = q11EdgeS000G022082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G022082E0AtanIndex_exact : atIdx q11EdgeS000G022082E0AtanReduced = q11EdgeS000G022082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G022082E0AtanReduced = N3.frac (197615515650000000000) (12031776297393938047241) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12031776297393938047241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12031776297393938047240 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (197615515650000000000 : Int) * 8 < (1 : Int) * 12031776297393938047241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10450852172193938047240 rfl
  have hBridge13 : q11EdgeS000G022082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G022082E0AtanIndex]
theorem q11EdgeS000G022082E0AtanRatio_exact : (q11EdgeS000G022082E0AtanReduced - (q11EdgeS000G022082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G022082E0AtanReduced * ((q11EdgeS000G022082E0AtanIndex : Rat) / 4)) = q11EdgeS000G022082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G022082E0AtanReduced = N3.frac (197615515650000000000) (12031776297393938047241) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G022082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G022082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G022082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G022082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12031776297393938047241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12031776297393938047241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((197615515650000000000 : Int) * 1 - (0 : Int) * 12031776297393938047241) * (12031776297393938047241 : Int) = (197615515650000000000 : Int) * 12031776297393938047241 * 1 := rfl
  have hBridge16 : (q11EdgeS000G022082E0AtanReduced - ((q11EdgeS000G022082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (197615515650000000000) (12031776297393938047241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12031776297393938047241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197615515650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12031776297393938047241 * 1 := rfl
  have hBridge22 : (q11EdgeS000G022082E0AtanReduced * ((q11EdgeS000G022082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G022082E0AtanReduced * ((q11EdgeS000G022082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12031776297393938047241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12031776297393938047241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (197615515650000000000 : Int) * 1 * (12031776297393938047241 : Int) = (197615515650000000000 : Int) * 12031776297393938047241 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082E0AtanReduced - ((q11EdgeS000G022082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082E0AtanReduced * ((q11EdgeS000G022082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (197615515650000000000) (12031776297393938047241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G022082E0AtanRatio = N3.frac (197615515650000000000) (12031776297393938047241) := rfl
  have hInt35 : (12031776297393938047241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12031776297393938047241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (197615515650000000000 : Int) * 12031776297393938047241 = (197615515650000000000 : Int) * 12031776297393938047241 := rfl
  have hBridge38 : ((q11EdgeS000G022082E0AtanReduced - ((q11EdgeS000G022082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082E0AtanReduced * ((q11EdgeS000G022082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G022082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G022082E0AtanDown_exact : rdn q11EdgeS000G022082E0AtanRatio = q11EdgeS000G022082E0AtanDown := by
  have hBridge1 : q11EdgeS000G022082E0AtanRatio = N3.frac (197615515650000000000) (12031776297393938047241) := rfl
  have hInt2 : 0 < (12031776297393938047241 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18058892711 : Int) * 12031776297393938047241 ≤ (197615515650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8735146597493931439649 rfl
  have hInt4 : (197615515650000000000 : Int) * 1099511627776 < ((18058892711 : Int)+1) * 12031776297393938047241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3296629699900006607591 rfl
  have hBridge5 : (rdn q11EdgeS000G022082E0AtanRatio) = N3.frac (18058892711) 1099511627776 := root129_rdn_cert (18058892711 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082E0AtanDown = N3.frac (18058892711) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18058892711 : Int) * 1099511627776 = (18058892711 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G022082E0AtanRatio) = q11EdgeS000G022082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G022082E0AtanUp_exact : rup q11EdgeS000G022082E0AtanRatio = q11EdgeS000G022082E0AtanUp := by
  have hBridge1 : q11EdgeS000G022082E0AtanRatio = N3.frac (197615515650000000000) (12031776297393938047241) := rfl
  have hInt2 : 0 < (12031776297393938047241 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18058892712 : Int)-1) * 12031776297393938047241 < (197615515650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8735146597493931439648 rfl
  have hInt4 : (197615515650000000000 : Int) * 1099511627776 ≤ (18058892712 : Int) * 12031776297393938047241 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3296629699900006607592 rfl
  have hBridge5 : (rup q11EdgeS000G022082E0AtanRatio) = N3.frac (18058892712) 1099511627776 := root129_rup_cert (18058892712 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082E0AtanUp = N3.frac (2257361589) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18058892712 : Int) * 137438953472 = (2257361589 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G022082E0AtanRatio) = q11EdgeS000G022082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G022082E0AtanH0 : Rat := ((8946691389629194815234779590158063846559759261748290733479841289883009453776198223766800526726391287941601509326335932075573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G022082E0AtanH1 : Rat := ((2466665789514091529347356103856712826858506013708549182180244200229515264749700609483265183611951227 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G022082E0AtanH2 : Rat := ((1224189133441622854772497187791254487513758131563859219587100603367723316693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G022082E0AtanH3 : Rat := ((144658310834159184312614278098282280142119683518815 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G022082E0AtanH4 : Rat := ((13295248903307394241402247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G022082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082E0AtanP1 : Rat := ((326123605947408929521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G022082E0AtanP2 : Rat := ((106356606356140856906742566146127145289441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G022082E0AtanP3 : Rat := ((34685399981193768717573828205234555329778120533433935514487761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G022082E0AtanP4 : Rat := ((11311727715595101723901905660334050614926431272191532388350232681653399035666092481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G022082E0AtanP5 : Rat := ((3689021432105121140605586202031052231661288100625120828718795760457118250171465612898580381621197031601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G022082E0AtanP6 : Rat := ((1203076971855396691306744856707790025071601645118926221091582259916746537004121776831480444452486729653326983836726218793121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G022082E0AtanH6_exact : hsum (-q11EdgeS000G022082E0AtanDown ^ 2) 6 0 = q11EdgeS000G022082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G022082E0AtanDown = N3.frac (18058892711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18058892711 : Int) * (18058892711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326123605947408929521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E0AtanDown ^ 2) = (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) := pow_two q11EdgeS000G022082E0AtanDown
  have hBridge8 : (q11EdgeS000G022082E0AtanDown ^ 2) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082E0AtanDown ^ 2)) = N3.frac (-326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G022082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G022082E0AtanH5_exact : hsum (-q11EdgeS000G022082E0AtanDown ^ 2) 5 1 = q11EdgeS000G022082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G022082E0AtanDown = N3.frac (18058892711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18058892711 : Int) * (18058892711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326123605947408929521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E0AtanDown ^ 2) = (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) := pow_two q11EdgeS000G022082E0AtanDown
  have hBridge8 : (q11EdgeS000G022082E0AtanDown ^ 2) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082E0AtanDown ^ 2)) = N3.frac (-326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-326123605947408929521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH6)) = q11EdgeS000G022082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082E0AtanDown ^ 2) 5 0 q11EdgeS000G022082E0AtanH6 q11EdgeS000G022082E0AtanH5 q11EdgeS000G022082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0b562f68839e69c0 : q11EdgeS000G022082E0AtanH4 = N3.frac (13295248903307394241402247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G022082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E0AtanH4_exact : hsum (-q11EdgeS000G022082E0AtanDown ^ 2) 4 2 = q11EdgeS000G022082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G022082E0AtanDown = N3.frac (18058892711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18058892711 : Int) * (18058892711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326123605947408929521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E0AtanDown ^ 2) = (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) := pow_two q11EdgeS000G022082E0AtanDown
  have hBridge8 : (q11EdgeS000G022082E0AtanDown ^ 2) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082E0AtanDown ^ 2)) = N3.frac (-326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082E0AtanH4 = N3.frac (13295248903307394241402247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0b562f68839e69c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-326123605947408929521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-326123605947408929521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH5) = N3.frac (-326123605947408929521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-326123605947408929521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295248903307394241402247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH5)) = N3.frac (13295248903307394241402247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295248903307394241402247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295248903307394241402247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH5)) = q11EdgeS000G022082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082E0AtanDown ^ 2) 4 1 q11EdgeS000G022082E0AtanH5 q11EdgeS000G022082E0AtanH4 q11EdgeS000G022082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a534f810812c131a : q11EdgeS000G022082E0AtanH3 = N3.frac (144658310834159184312614278098282280142119683518815) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G022082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E0AtanH3_exact : hsum (-q11EdgeS000G022082E0AtanDown ^ 2) 3 3 = q11EdgeS000G022082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G022082E0AtanDown = N3.frac (18058892711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18058892711 : Int) * (18058892711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326123605947408929521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E0AtanDown ^ 2) = (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) := pow_two q11EdgeS000G022082E0AtanDown
  have hBridge8 : (q11EdgeS000G022082E0AtanDown ^ 2) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082E0AtanDown ^ 2)) = N3.frac (-326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082E0AtanH3 = N3.frac (144658310834159184312614278098282280142119683518815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a534f810812c131a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082E0AtanH4 = N3.frac (13295248903307394241402247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0b562f68839e69c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-326123605947408929521 : Int) * (13295248903307394241402247 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4335894514314941364360048661391257688234033687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH4) = N3.frac (-4335894514314941364360048661391257688234033687) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4335894514314941364360048661391257688234033687 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144658310834159184312614278098282280142119683518815 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH4)) = N3.frac (144658310834159184312614278098282280142119683518815) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144658310834159184312614278098282280142119683518815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144658310834159184312614278098282280142119683518815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH4)) = q11EdgeS000G022082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082E0AtanDown ^ 2) 3 2 q11EdgeS000G022082E0AtanH4 q11EdgeS000G022082E0AtanH3 q11EdgeS000G022082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4071105c4c40de83 : q11EdgeS000G022082E0AtanH2 = N3.frac (1224189133441622854772497187791254487513758131563859219587100603367723316693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G022082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E0AtanH2_exact : hsum (-q11EdgeS000G022082E0AtanDown ^ 2) 2 4 = q11EdgeS000G022082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G022082E0AtanDown = N3.frac (18058892711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18058892711 : Int) * (18058892711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326123605947408929521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E0AtanDown ^ 2) = (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) := pow_two q11EdgeS000G022082E0AtanDown
  have hBridge8 : (q11EdgeS000G022082E0AtanDown ^ 2) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082E0AtanDown ^ 2)) = N3.frac (-326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082E0AtanH2 = N3.frac (1224189133441622854772497187791254487513758131563859219587100603367723316693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4071105c4c40de83
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082E0AtanH3 = N3.frac (144658310834159184312614278098282280142119683518815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a534f810812c131a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-326123605947408929521 : Int) * (144658310834159184312614278098282280142119683518815 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-47176489959497125745596044717608790937641794188943678234498825612437615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH3) = N3.frac (-47176489959497125745596044717608790937641794188943678234498825612437615) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-47176489959497125745596044717608790937641794188943678234498825612437615 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224189133441622854772497187791254487513758131563859219587100603367723316693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH3)) = N3.frac (1224189133441622854772497187791254487513758131563859219587100603367723316693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224189133441622854772497187791254487513758131563859219587100603367723316693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224189133441622854772497187791254487513758131563859219587100603367723316693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH3)) = q11EdgeS000G022082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082E0AtanDown ^ 2) 2 3 q11EdgeS000G022082E0AtanH3 q11EdgeS000G022082E0AtanH2 q11EdgeS000G022082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_262fe807b945dc61 : q11EdgeS000G022082E0AtanH1 = N3.frac (2466665789514091529347356103856712826858506013708549182180244200229515264749700609483265183611951227) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G022082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E0AtanH1_exact : hsum (-q11EdgeS000G022082E0AtanDown ^ 2) 1 5 = q11EdgeS000G022082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G022082E0AtanDown = N3.frac (18058892711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18058892711 : Int) * (18058892711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326123605947408929521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E0AtanDown ^ 2) = (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) := pow_two q11EdgeS000G022082E0AtanDown
  have hBridge8 : (q11EdgeS000G022082E0AtanDown ^ 2) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082E0AtanDown ^ 2)) = N3.frac (-326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082E0AtanH1 = N3.frac (2466665789514091529347356103856712826858506013708549182180244200229515264749700609483265183611951227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_262fe807b945dc61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082E0AtanH2 = N3.frac (1224189133441622854772497187791254487513758131563859219587100603367723316693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4071105c4c40de83
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-326123605947408929521 : Int) * (1224189133441622854772497187791254487513758131563859219587100603367723316693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-399236974559615818893966769119865507617709613384767108588856805148518526939225793256026799794053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH2) = N3.frac (-399236974559615818893966769119865507617709613384767108588856805148518526939225793256026799794053) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-399236974559615818893966769119865507617709613384767108588856805148518526939225793256026799794053 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466665789514091529347356103856712826858506013708549182180244200229515264749700609483265183611951227 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH2)) = N3.frac (2466665789514091529347356103856712826858506013708549182180244200229515264749700609483265183611951227) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466665789514091529347356103856712826858506013708549182180244200229515264749700609483265183611951227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466665789514091529347356103856712826858506013708549182180244200229515264749700609483265183611951227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH2)) = q11EdgeS000G022082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082E0AtanDown ^ 2) 1 4 q11EdgeS000G022082E0AtanH2 q11EdgeS000G022082E0AtanH1 q11EdgeS000G022082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9651bc6c4043dd1b : q11EdgeS000G022082E0AtanH0 = N3.frac (8946691389629194815234779590158063846559759261748290733479841289883009453776198223766800526726391287941601509326335932075573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G022082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E0AtanH0_exact : hsum (-q11EdgeS000G022082E0AtanDown ^ 2) 0 6 = q11EdgeS000G022082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G022082E0AtanDown = N3.frac (18058892711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18058892711 : Int) * (18058892711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326123605947408929521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082E0AtanDown ^ 2) = (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) := pow_two q11EdgeS000G022082E0AtanDown
  have hBridge8 : (q11EdgeS000G022082E0AtanDown ^ 2) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082E0AtanDown ^ 2)) = N3.frac (-326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082E0AtanH0 = N3.frac (8946691389629194815234779590158063846559759261748290733479841289883009453776198223766800526726391287941601509326335932075573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9651bc6c4043dd1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082E0AtanH1 = N3.frac (2466665789514091529347356103856712826858506013708549182180244200229515264749700609483265183611951227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_262fe807b945dc61
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-326123605947408929521 : Int) * (2466665789514091529347356103856712826858506013708549182180244200229515264749700609483265183611951227 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-804437941943447922980340832372297992671310404968738478393380530334556512156515624920622389286297983802981559234132472267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH1) = N3.frac (-804437941943447922980340832372297992671310404968738478393380530334556512156515624920622389286297983802981559234132472267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-804437941943447922980340832372297992671310404968738478393380530334556512156515624920622389286297983802981559234132472267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946691389629194815234779590158063846559759261748290733479841289883009453776198223766800526726391287941601509326335932075573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH1)) = N3.frac (8946691389629194815234779590158063846559759261748290733479841289883009453776198223766800526726391287941601509326335932075573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946691389629194815234779590158063846559759261748290733479841289883009453776198223766800526726391287941601509326335932075573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946691389629194815234779590158063846559759261748290733479841289883009453776198223766800526726391287941601509326335932075573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082E0AtanDown ^ 2)) * q11EdgeS000G022082E0AtanH1)) = q11EdgeS000G022082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082E0AtanDown ^ 2) 0 5 q11EdgeS000G022082E0AtanH1 q11EdgeS000G022082E0AtanH0 q11EdgeS000G022082E0AtanH1_exact hBridge33
theorem q11EdgeS000G022082E0AtanP0_exact : (q11EdgeS000G022082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G022082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G022082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_042135513662e8f8 : q11EdgeS000G022082E0AtanP1 = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G022082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E0AtanP1_exact : (q11EdgeS000G022082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G022082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G022082E0AtanP1 = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_042135513662e8f8
  have hBridge2 : q11EdgeS000G022082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082E0AtanDown = N3.frac (18058892711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18058892711 : Int) * (18058892711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326123605947408929521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E0AtanDown ^ 2) = (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) := pow_two q11EdgeS000G022082E0AtanDown
  have hBridge10 : (q11EdgeS000G022082E0AtanDown ^ 2) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (326123605947408929521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326123605947408929521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082E0AtanP0 * (q11EdgeS000G022082E0AtanDown ^ 2)) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (326123605947408929521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (326123605947408929521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082E0AtanP0 * (q11EdgeS000G022082E0AtanDown ^ 2)) = q11EdgeS000G022082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E0AtanDown ^ 2) 0 q11EdgeS000G022082E0AtanP0 q11EdgeS000G022082E0AtanP1 q11EdgeS000G022082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_caa913496b1db3bd : q11EdgeS000G022082E0AtanP2 = N3.frac (106356606356140856906742566146127145289441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G022082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E0AtanP2_exact : (q11EdgeS000G022082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G022082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G022082E0AtanP2 = N3.frac (106356606356140856906742566146127145289441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_caa913496b1db3bd
  have hBridge2 : q11EdgeS000G022082E0AtanP1 = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_042135513662e8f8
  have hBridge3 : q11EdgeS000G022082E0AtanDown = N3.frac (18058892711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18058892711 : Int) * (18058892711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326123605947408929521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E0AtanDown ^ 2) = (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) := pow_two q11EdgeS000G022082E0AtanDown
  have hBridge10 : (q11EdgeS000G022082E0AtanDown ^ 2) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (326123605947408929521 : Int) * (326123605947408929521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (106356606356140856906742566146127145289441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082E0AtanP1 * (q11EdgeS000G022082E0AtanDown ^ 2)) = N3.frac (106356606356140856906742566146127145289441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106356606356140856906742566146127145289441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (106356606356140856906742566146127145289441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082E0AtanP1 * (q11EdgeS000G022082E0AtanDown ^ 2)) = q11EdgeS000G022082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E0AtanDown ^ 2) 1 q11EdgeS000G022082E0AtanP1 q11EdgeS000G022082E0AtanP2 q11EdgeS000G022082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1c7bedf9f16518f4 : q11EdgeS000G022082E0AtanP3 = N3.frac (34685399981193768717573828205234555329778120533433935514487761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G022082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E0AtanP3_exact : (q11EdgeS000G022082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G022082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G022082E0AtanP3 = N3.frac (34685399981193768717573828205234555329778120533433935514487761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c7bedf9f16518f4
  have hBridge2 : q11EdgeS000G022082E0AtanP2 = N3.frac (106356606356140856906742566146127145289441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_caa913496b1db3bd
  have hBridge3 : q11EdgeS000G022082E0AtanDown = N3.frac (18058892711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18058892711 : Int) * (18058892711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326123605947408929521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E0AtanDown ^ 2) = (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) := pow_two q11EdgeS000G022082E0AtanDown
  have hBridge10 : (q11EdgeS000G022082E0AtanDown ^ 2) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106356606356140856906742566146127145289441 : Int) * (326123605947408929521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (34685399981193768717573828205234555329778120533433935514487761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082E0AtanP2 * (q11EdgeS000G022082E0AtanDown ^ 2)) = N3.frac (34685399981193768717573828205234555329778120533433935514487761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34685399981193768717573828205234555329778120533433935514487761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (34685399981193768717573828205234555329778120533433935514487761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082E0AtanP2 * (q11EdgeS000G022082E0AtanDown ^ 2)) = q11EdgeS000G022082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E0AtanDown ^ 2) 2 q11EdgeS000G022082E0AtanP2 q11EdgeS000G022082E0AtanP3 q11EdgeS000G022082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_32f0ff79dc20dadd : q11EdgeS000G022082E0AtanP4 = N3.frac (11311727715595101723901905660334050614926431272191532388350232681653399035666092481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G022082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E0AtanP4_exact : (q11EdgeS000G022082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G022082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G022082E0AtanP4 = N3.frac (11311727715595101723901905660334050614926431272191532388350232681653399035666092481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_32f0ff79dc20dadd
  have hBridge2 : q11EdgeS000G022082E0AtanP3 = N3.frac (34685399981193768717573828205234555329778120533433935514487761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c7bedf9f16518f4
  have hBridge3 : q11EdgeS000G022082E0AtanDown = N3.frac (18058892711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18058892711 : Int) * (18058892711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326123605947408929521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E0AtanDown ^ 2) = (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) := pow_two q11EdgeS000G022082E0AtanDown
  have hBridge10 : (q11EdgeS000G022082E0AtanDown ^ 2) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34685399981193768717573828205234555329778120533433935514487761 : Int) * (326123605947408929521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11311727715595101723901905660334050614926431272191532388350232681653399035666092481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082E0AtanP3 * (q11EdgeS000G022082E0AtanDown ^ 2)) = N3.frac (11311727715595101723901905660334050614926431272191532388350232681653399035666092481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11311727715595101723901905660334050614926431272191532388350232681653399035666092481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11311727715595101723901905660334050614926431272191532388350232681653399035666092481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082E0AtanP3 * (q11EdgeS000G022082E0AtanDown ^ 2)) = q11EdgeS000G022082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E0AtanDown ^ 2) 3 q11EdgeS000G022082E0AtanP3 q11EdgeS000G022082E0AtanP4 q11EdgeS000G022082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dfb52cd7cc88138a : q11EdgeS000G022082E0AtanP5 = N3.frac (3689021432105121140605586202031052231661288100625120828718795760457118250171465612898580381621197031601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G022082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E0AtanP5_exact : (q11EdgeS000G022082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G022082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G022082E0AtanP5 = N3.frac (3689021432105121140605586202031052231661288100625120828718795760457118250171465612898580381621197031601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dfb52cd7cc88138a
  have hBridge2 : q11EdgeS000G022082E0AtanP4 = N3.frac (11311727715595101723901905660334050614926431272191532388350232681653399035666092481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_32f0ff79dc20dadd
  have hBridge3 : q11EdgeS000G022082E0AtanDown = N3.frac (18058892711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18058892711 : Int) * (18058892711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326123605947408929521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E0AtanDown ^ 2) = (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) := pow_two q11EdgeS000G022082E0AtanDown
  have hBridge10 : (q11EdgeS000G022082E0AtanDown ^ 2) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11311727715595101723901905660334050614926431272191532388350232681653399035666092481 : Int) * (326123605947408929521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3689021432105121140605586202031052231661288100625120828718795760457118250171465612898580381621197031601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082E0AtanP4 * (q11EdgeS000G022082E0AtanDown ^ 2)) = N3.frac (3689021432105121140605586202031052231661288100625120828718795760457118250171465612898580381621197031601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3689021432105121140605586202031052231661288100625120828718795760457118250171465612898580381621197031601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3689021432105121140605586202031052231661288100625120828718795760457118250171465612898580381621197031601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082E0AtanP4 * (q11EdgeS000G022082E0AtanDown ^ 2)) = q11EdgeS000G022082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E0AtanDown ^ 2) 4 q11EdgeS000G022082E0AtanP4 q11EdgeS000G022082E0AtanP5 q11EdgeS000G022082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c1f449fb61453ab4 : q11EdgeS000G022082E0AtanP6 = N3.frac (1203076971855396691306744856707790025071601645118926221091582259916746537004121776831480444452486729653326983836726218793121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G022082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E0AtanP6_exact : (q11EdgeS000G022082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G022082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G022082E0AtanP6 = N3.frac (1203076971855396691306744856707790025071601645118926221091582259916746537004121776831480444452486729653326983836726218793121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c1f449fb61453ab4
  have hBridge2 : q11EdgeS000G022082E0AtanP5 = N3.frac (3689021432105121140605586202031052231661288100625120828718795760457118250171465612898580381621197031601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dfb52cd7cc88138a
  have hBridge3 : q11EdgeS000G022082E0AtanDown = N3.frac (18058892711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18058892711 : Int) * (18058892711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326123605947408929521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082E0AtanDown ^ 2) = (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanDown) := pow_two q11EdgeS000G022082E0AtanDown
  have hBridge10 : (q11EdgeS000G022082E0AtanDown ^ 2) = N3.frac (326123605947408929521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3689021432105121140605586202031052231661288100625120828718795760457118250171465612898580381621197031601 : Int) * (326123605947408929521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1203076971855396691306744856707790025071601645118926221091582259916746537004121776831480444452486729653326983836726218793121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082E0AtanP5 * (q11EdgeS000G022082E0AtanDown ^ 2)) = N3.frac (1203076971855396691306744856707790025071601645118926221091582259916746537004121776831480444452486729653326983836726218793121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1203076971855396691306744856707790025071601645118926221091582259916746537004121776831480444452486729653326983836726218793121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1203076971855396691306744856707790025071601645118926221091582259916746537004121776831480444452486729653326983836726218793121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082E0AtanP5 * (q11EdgeS000G022082E0AtanDown ^ 2)) = q11EdgeS000G022082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082E0AtanDown ^ 2) 5 q11EdgeS000G022082E0AtanP5 q11EdgeS000G022082E0AtanP6 q11EdgeS000G022082E0AtanP5_exact hBridge19
def q11EdgeS000G022082E0AtanSeries : QI := ⟨((2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649 : Rat) / (45045 * 2 ^ 520)), ((2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G022082E0AtanShifted : QI := ⟨((2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649 : Rat) / (45045 * 2 ^ 520)), ((2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G022082E0AtanPositive : QI := ⟨((4583843235922963853784489949010829158554862217356299033055379131075604899982620227244431493317822444403221439137045018182860532079670170505961908048153147061759747160540530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4583843235925645951490754377328721041767454022328354115391115803452685044727398136597488862578005969917671846386946540499067485315408542951502731677068242388642939084844218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G022082E0AtanValue : QI := ⟨((854525778539 : Rat) / 549755813888), ((213631444635 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_ff2d16781cd38a9a : q11EdgeS000G022082E0AtanSeries.lo = N3.frac (2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e5c2006855d4b87 : q11EdgeS000G022082E0AtanSeries.hi = N3.frac (2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E0AtanSeries_exact : atser q11EdgeS000G022082E0AtanRatio = q11EdgeS000G022082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G022082E0AtanRatio q11EdgeS000G022082E0AtanDown q11EdgeS000G022082E0AtanUp q11EdgeS000G022082E0AtanH0 q11EdgeS000G022082E0AtanP6 q11EdgeS000G022082E0AtanSeries
    q11EdgeS000G022082E0AtanDown_exact q11EdgeS000G022082E0AtanUp_exact q11EdgeS000G022082E0AtanH0_exact q11EdgeS000G022082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082E0AtanDown = N3.frac (18058892711) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G022082E0AtanUp = N3.frac (2257361589) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G022082E0AtanH0 = N3.frac (8946691389629194815234779590158063846559759261748290733479841289883009453776198223766800526726391287941601509326335932075573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9651bc6c4043dd1b
  have hBridge7 : q11EdgeS000G022082E0AtanP6 = N3.frac (1203076971855396691306744856707790025071601645118926221091582259916746537004121776831480444452486729653326983836726218793121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c1f449fb61453ab4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (18058892711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18058892711 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G022082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18058892711 : Int) * (8946691389629194815234779590158063846559759261748290733479841289883009453776198223766800526726391287941601509326335932075573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (161567339923741127241642352894397026536510658957900948643547949535305117467543077528473420995890188321142489690439966484096956350848403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanH0) = N3.frac (161567339923741127241642352894397026536510658957900948643547949535305117467543077528473420995890188321142489690439966484096956350848403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18058892711 : Int) * (1203076971855396691306744856707790025071601645118926221091582259916746537004121776831480444452486729653326983836726218793121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (21726237957811375454652891757937048740684054202133785462217549337067441503938226532578390873662052987960694225308669926665684043841031 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanP6) = N3.frac (21726237957811375454652891757937048740684054202133785462217549337067441503938226532578390873662052987960694225308669926665684043841031) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21726237957811375454652891757937048740684054202133785462217549337067441503938226532578390873662052987960694225308669926665684043841031 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (21726237957811375454652891757937048740684054202133785462217549337067441503938226532578390873662052987960694225308669926665684043841031 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanP6) / (13 : Rat)) = N3.frac (21726237957811375454652891757937048740684054202133785462217549337067441503938226532578390873662052987960694225308669926665684043841031) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((161567339923741127241642352894397026536510658957900948643547949535305117467543077528473420995890188321142489690439966484096956350848403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (21726237957811375454652891757937048740684054202133785462217549337067441503938226532578390873662052987960694225308669926665684043841031 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanH0) - ((q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanP6) / (13 : Rat))) = N3.frac (2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((161567339923741127241642352894397026536510658957900948643547949535305117467543077528473420995890188321142489690439966484096956350848403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (21726237957811375454652891757937048740684054202133785462217549337067441503938226532578390873662052987960694225308669926665684043841031 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2539198074923433827688105010564336688475176025442461876047187396903537145208652960729229682933802233184825210906047809825083072672103527248543222575847879052479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanH0) + ((q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanP6) / (13 : Rat))) = N3.frac (2539198074923433827688105010564336688475176025442461876047187396903537145208652960729229682933802233184825210906047809825083072672103527248543222575847879052479) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2257361589 : Int) * 1099511627776 - (18058892711 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G022082E0AtanUp - q11EdgeS000G022082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2539198074923433827688105010564336688475176025442461876047187396903537145208652960729229682933802233184825210906047809825083072672103527248543222575847879052479 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanH0) + ((q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G022082E0AtanUp - q11EdgeS000G022082E0AtanDown)) = N3.frac (2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G022082E0AtanSeries.lo = N3.frac (2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff2d16781cd38a9a
  have hBridge52 : q11EdgeS000G022082E0AtanSeries.hi = N3.frac (2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e5c2006855d4b87
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanH0) - ((q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanP6) / (13 : Rat))) = q11EdgeS000G022082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanH0) + ((q11EdgeS000G022082E0AtanDown * q11EdgeS000G022082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G022082E0AtanUp - q11EdgeS000G022082E0AtanDown)) = q11EdgeS000G022082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2cd7b50d9caacdfa : q11EdgeS000G022082E0AtanShifted.lo = N3.frac (2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89170e4158fb4963 : q11EdgeS000G022082E0AtanShifted.hi = N3.frac (2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E0AtanShifted_exact : atanS q11EdgeS000G022082E0AtanReduced = q11EdgeS000G022082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G022082E0AtanReduced q11EdgeS000G022082E0AtanRatio q11EdgeS000G022082E0AtanIndex q11EdgeS000G022082E0AtanSeries q11EdgeS000G022082E0AtanShifted
    q11EdgeS000G022082E0AtanIndex_exact q11EdgeS000G022082E0AtanRatio_exact q11EdgeS000G022082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082E0AtanSeries.lo = N3.frac (2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff2d16781cd38a9a
  have hBridge5 : q11EdgeS000G022082E0AtanSeries.hi = N3.frac (2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e5c2006855d4b87
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G022082E0AtanSeries.lo) = N3.frac (2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G022082E0AtanSeries.hi) = N3.frac (2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G022082E0AtanShifted.lo = N3.frac (2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2cd7b50d9caacdfa
  have hBridge17 : q11EdgeS000G022082E0AtanShifted.hi = N3.frac (2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89170e4158fb4963
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G022082E0AtanSeries.lo) = q11EdgeS000G022082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G022082E0AtanSeries.hi) = q11EdgeS000G022082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G022082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_771acd7590a5c4af : q11EdgeS000G022082E0AtanPositive.lo = N3.frac (4583843235922963853784489949010829158554862217356299033055379131075604899982620227244431493317822444403221439137045018182860532079670170505961908048153147061759747160540530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6194edeb0964edce : q11EdgeS000G022082E0AtanPositive.hi = N3.frac (4583843235925645951490754377328721041767454022328354115391115803452685044727398136597488862578005969917671846386946540499067485315408542951502731677068242388642939084844218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082E0AtanPositive_exact : atanP q11EdgeS000G022082E0AtanMagnitude = q11EdgeS000G022082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G022082E0AtanMagnitude q11EdgeS000G022082E0AtanReduced q11EdgeS000G022082E0AtanShifted q11EdgeS000G022082E0AtanPositive
    q11EdgeS000G022082E0AtanReduced_exact q11EdgeS000G022082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082E0AtanMagnitude = N3.frac (12031776297393938047241) (197615515650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt7 : (1 : Int) * 197615515650000000000 < (12031776297393938047241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11834160781743938047240 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G022082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G022082E0AtanShifted.lo = N3.frac (2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2cd7b50d9caacdfa
  have hBridge24 : q11EdgeS000G022082E0AtanShifted.hi = N3.frac (2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89170e4158fb4963
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2539198075064052991137088880626920735691209201684907479383531022393987870454977830704366025292121421597320206746942213937446834000428981313016763387469720030399 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4583843235922963853784489949010829158554862217356299033055379131075604899982620227244431493317822444403221439137045018182860532079670170505961908048153147061759747160540530557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082E0AtanShifted.hi) = N3.frac (4583843235922963853784489949010829158554862217356299033055379131075604899982620227244431493317822444403221439137045018182860532079670170505961908048153147061759747160540530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2539198074923433827687954447735289055643275280902579372299414456407916358075399793112323805564179941274954442657293331797876505061122138165951429385424060707649 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4583843235925645951490754377328721041767454022328354115391115803452685044727398136597488862578005969917671846386946540499067485315408542951502731677068242388642939084844218499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082E0AtanShifted.lo) = N3.frac (4583843235925645951490754377328721041767454022328354115391115803452685044727398136597488862578005969917671846386946540499067485315408542951502731677068242388642939084844218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G022082E0AtanPositive.lo = N3.frac (4583843235922963853784489949010829158554862217356299033055379131075604899982620227244431493317822444403221439137045018182860532079670170505961908048153147061759747160540530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_771acd7590a5c4af
  have hBridge46 : q11EdgeS000G022082E0AtanPositive.hi = N3.frac (4583843235925645951490754377328721041767454022328354115391115803452685044727398136597488862578005969917671846386946540499067485315408542951502731677068242388642939084844218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6194edeb0964edce
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4583843235922963853784489949010829158554862217356299033055379131075604899982620227244431493317822444403221439137045018182860532079670170505961908048153147061759747160540530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4583843235922963853784489949010829158554862217356299033055379131075604899982620227244431493317822444403221439137045018182860532079670170505961908048153147061759747160540530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082E0AtanShifted.hi) = q11EdgeS000G022082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4583843235925645951490754377328721041767454022328354115391115803452685044727398136597488862578005969917671846386946540499067485315408542951502731677068242388642939084844218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4583843235925645951490754377328721041767454022328354115391115803452685044727398136597488862578005969917671846386946540499067485315408542951502731677068242388642939084844218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082E0AtanShifted.lo) = q11EdgeS000G022082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G022082E0AtanValue_exact : atanI q11EdgeS000G022082E0AtanArgument = q11EdgeS000G022082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G022082E0AtanArgument q11EdgeS000G022082E0AtanMagnitude q11EdgeS000G022082E0AtanPositive q11EdgeS000G022082E0AtanValue
    q11EdgeS000G022082E0AtanMagnitude_exact q11EdgeS000G022082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082E0AtanArgument = N3.frac (12031776297393938047241) (197615515650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197615515650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197615515649999999999 rfl
  have hInt7 : (0 : Int) * 197615515650000000000 ≤ (12031776297393938047241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031776297393938047241 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G022082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082E0AtanPositive.lo = N3.frac (4583843235922963853784489949010829158554862217356299033055379131075604899982620227244431493317822444403221439137045018182860532079670170505961908048153147061759747160540530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_771acd7590a5c4af
  have hBridge10 : q11EdgeS000G022082E0AtanPositive.hi = N3.frac (4583843235925645951490754377328721041767454022328354115391115803452685044727398136597488862578005969917671846386946540499067485315408542951502731677068242388642939084844218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6194edeb0964edce
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1709051557078 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4583843235922963853784489949010829158554862217356299033055379131075604899982620227244431493317822444403221439137045018182860532079670170505961908048153147061759747160540530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1388720421455977479287894376626354486230769520646196771071774994803296930559517021943822399337154830738193488075647280873319096410460291815010445900213008320112748749737951232 rfl
  have hInt13 : (4583843235922963853784489949010829158554862217356299033055379131075604899982620227244431493317822444403221439137045018182860532079670170505961908048153147061759747160540530557 : Int) * 1099511627776 < ((1709051557078 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1560277177197656731406988221245629590001203298634000297773722198714510006621454284550515626839252224439040325654871587098884730011727858786733224605055830079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G022082E0AtanPositive.lo) = N3.frac (1709051557078) 1099511627776 := root129_rdn_cert (1709051557078 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1709051557080 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4583843235925645951490754377328721041767454022328354115391115803452685044727398136597488862578005969917671846386946540499067485315408542951502731677068242388642939084844218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1388720437671420760684385874609274154661010472265532483647283023625941181764828873026177376052542860926294091938225351217323414849809042101426619154493335225878453218101428223 rfl
  have hInt17 : (4583843235925645951490754377328721041767454022328354115391115803452685044727398136597488862578005969917671846386946540499067485315408542951502731677068242388642939084844218499 : Int) * 1099511627776 ≤ (1709051557080 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1560277160982213450010496723262709921570962347014664585198214169891865755416142433468160650123864194250939721792293516754880411572379108500317051350775503174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G022082E0AtanPositive.hi) = N3.frac (1709051557080) 1099511627776 := root129_rup_cert (1709051557080 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G022082E0AtanValue.lo = N3.frac (854525778539) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G022082E0AtanValue.hi = N3.frac (213631444635) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709051557078 : Int) * 549755813888 = (854525778539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G022082E0AtanPositive.lo) = q11EdgeS000G022082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709051557080 : Int) * 137438953472 = (213631444635 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G022082E0AtanPositive.hi) = q11EdgeS000G022082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G022082E0 : EV := ⟨⟨((-127648969723 : Rat) / 549755813888), ((-127648969595 : Rat) / 549755813888)⟩, ⟨((1930633120325 : Rat) / 2199023255552), ((1930633120537 : Rat) / 2199023255552)⟩, ⟨((854525778539 : Rat) / 549755813888), ((213631444635 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G022082E0AtU_exact : edge q11EdgeS000G022082E0U q11EdgeS000G022082Y = q11EdgeS000G022082E0 := by
  refine q11Edge082_exact q11EdgeS000G022082E0U q11EdgeS000G022082Y q11EdgeS000G022082E0LogArgument q11EdgeS000G022082E0AtanArgument q11EdgeS000G022082E0LogValue q11EdgeS000G022082E0AtanValue q11EdgeS000G022082E0
    q11EdgeS000G022082E0LogArgument_exact q11EdgeS000G022082E0AtanArgument_exact q11EdgeS000G022082E0LogValue_exact q11EdgeS000G022082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082E0U = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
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
  have hInt18 : (0 : Int) * 5001489364887230045000 ≤ (12031776297393938047241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031776297393938047241 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G022082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000297872977446009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000297872977446008 rfl
  have hInt22 : (0 : Int) * 1000297872977446009 ≤ (39523103130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39523103130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G022082E0LogValue.lo = N3.frac (1930633120325) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G022082E0LogValue.hi = N3.frac (1930633120537) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1930633120325 : Int) * (2199023255552 : Int) = (1930633120325 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E0LogValue.lo) = N3.frac (1930633120325) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1930633120537 : Int) * (2199023255552 : Int) = (1930633120537 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E0LogValue.hi) = N3.frac (1930633120537) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G022082E0AtanValue.lo = N3.frac (854525778539) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G022082E0AtanValue.hi = N3.frac (213631444635) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1930633120325 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268390135227 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E0LogValue.lo) - (1 : Rat)) = N3.frac (-268390135227) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031776297393938047241 : Int) * (-268390135227 : Int) * (10998391425783021450907447459840000 : Int) = (-3229210067478572400189072304258707 : Int) * 5001489364887230045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3229210067478572400189072304258707) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296246650696492754260721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39523103130000000 : Int) * (854525778539 : Int) * (4296246650696492754260721664 : Int) = (263855550565940919742734375 : Int) * 1000297872977446009 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G022082Y * q11EdgeS000G022082E0AtanValue.lo) = N3.frac (263855550565940919742734375) (4296246650696492754260721664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296246650696492754260721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10998391425783021450907447459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3229210067478572400189072304258707 : Int) * 4296246650696492754260721664 + (263855550565940919742734375 : Int) * 10998391425783021450907447459840000) * (10998391425783021450907447459840000 : Int) = (-2553739858029763645647672304258707 : Int) * 10998391425783021450907447459840000 * 4296246650696492754260721664 := rfl
  have hBridge57 : ((q11EdgeS000G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082E0AtanValue.lo)) = N3.frac (-2553739858029763645647672304258707) (10998391425783021450907447459840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1930633120537 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268390135015 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E0LogValue.hi) - (1 : Rat)) = N3.frac (-268390135015) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2199678285156604290181489491968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031776297393938047241 : Int) * (-268390135015 : Int) * (2199678285156604290181489491968000 : Int) = (-645842012985567165028311487648723 : Int) * 5001489364887230045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E0LogValue.hi) - (1 : Rat))) = N3.frac (-645842012985567165028311487648723) (2199678285156604290181489491968000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074061662674123188565180416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (39523103130000000 : Int) * (213631444635 : Int) * (1074061662674123188565180416 : Int) = (65963887641562423496484375 : Int) * 1000297872977446009 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G022082Y * q11EdgeS000G022082E0AtanValue.hi) = N3.frac (65963887641562423496484375) (1074061662674123188565180416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2199678285156604290181489491968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074061662674123188565180416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2199678285156604290181489491968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-645842012985567165028311487648723 : Int) * 1074061662674123188565180416 + (65963887641562423496484375 : Int) * 2199678285156604290181489491968000) * (2199678285156604290181489491968000 : Int) = (-510747971095647321707511487648723 : Int) * 2199678285156604290181489491968000 * 1074061662674123188565180416 := rfl
  have hBridge77 : ((q11EdgeS000G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082E0AtanValue.hi)) = N3.frac (-510747971095647321707511487648723) (2199678285156604290181489491968000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10998391425783021450907447459840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-255297939446 : Int) * 10998391425783021450907447459840000 ≤ (-2553739858029763645647672304258707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4202843226068350311735166257594368 rfl
  have hInt80 : (-2553739858029763645647672304258707 : Int) * 1099511627776 < ((-255297939446 : Int)+1) * 10998391425783021450907447459840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6795548199714671139172281202245631 rfl
  have hBridge81 : (rdn ((q11EdgeS000G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082E0AtanValue.lo))) = N3.frac (-255297939446) 1099511627776 := root129_rdn_cert (-255297939446 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2199678285156604290181489491968000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-255297939190 : Int)-1) * 2199678285156604290181489491968000 < (-510747971095647321707511487648723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009335107762927123385202300157951 rfl
  have hInt84 : (-510747971095647321707511487648723 : Int) * 1099511627776 ≤ (-255297939190 : Int) * 2199678285156604290181489491968000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1190343177393677166796287191810048 rfl
  have hBridge85 : (rup ((q11EdgeS000G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082E0AtanValue.hi))) = N3.frac (-255297939190) 1099511627776 := root129_rup_cert (-255297939190 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G022082E0.g.lo = N3.frac (-127648969723) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-255297939446 : Int) * 549755813888 = (-127648969723 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082E0AtanValue.lo))) = q11EdgeS000G022082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G022082E0.g.hi = N3.frac (-127648969595) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-255297939190 : Int) * 549755813888 = (-127648969595 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082E0AtanValue.hi))) = q11EdgeS000G022082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G022082E0.l.lo = N3.frac (1930633120325) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1930633120325 : Int) * 2199023255552 = (1930633120325 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E0LogValue.lo) = q11EdgeS000G022082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G022082E0.l.hi = N3.frac (1930633120537) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1930633120537 : Int) * 2199023255552 = (1930633120537 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082E0LogValue.hi) = q11EdgeS000G022082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G022082E0.a.lo = N3.frac (854525778539) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (854525778539 : Int) * 549755813888 = (854525778539 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G022082E0AtanValue.lo = q11EdgeS000G022082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G022082E0.a.hi = N3.frac (213631444635) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (213631444635 : Int) * 137438953472 = (213631444635 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G022082E0AtanValue.hi = q11EdgeS000G022082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G022082E0_exact : edge (q11EdgeS000G022082X) q11EdgeS000G022082Y = q11EdgeS000G022082E0 := by
  rw [q11EdgeS000G022082E0U_exact]
  exact q11EdgeS000G022082E0AtU_exact

end Li2Lean.P0.Q11Data
end
