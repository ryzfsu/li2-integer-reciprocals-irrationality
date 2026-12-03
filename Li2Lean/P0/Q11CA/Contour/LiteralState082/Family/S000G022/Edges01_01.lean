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
def q11EdgeS000G022082P01U : Rat := ((5078108892780613390183 : Rat) / 2500744682443615022500)
def q11EdgeS000G022082P01LogArgument : Rat := ((25796952899943951109145097879404996600773489 : Rat) / 6253723966770016940941164978187675506250000)
def q11EdgeS000G022082P01AtanArgument : Rat := ((725444127540087627169 : Rat) / 14115393975000000000)
theorem q11EdgeS000G022082P01U_exact : q11EdgeS000G022082X - pinnedEdge 1 = q11EdgeS000G022082P01U := by
  have hBridge1 : q11EdgeS000G022082X = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500744682443615022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031776297393938047241 : Int) * 32 - (12 : Int) * 5001489364887230045000) * (2500744682443615022500 : Int) = (5078108892780613390183 : Int) * 5001489364887230045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G022082X - pinnedEdge 1) = N3.frac (5078108892780613390183) (2500744682443615022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G022082P01U = N3.frac (5078108892780613390183) (2500744682443615022500) := rfl
  have hInt9 : (2500744682443615022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500744682443615022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5078108892780613390183 : Int) * 2500744682443615022500 = (5078108892780613390183 : Int) * 2500744682443615022500 := rfl
  have hBridge12 : (q11EdgeS000G022082X - pinnedEdge 1) = q11EdgeS000G022082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G022082P01LogArgument_exact : q11EdgeS000G022082P01U ^ 2 + q11EdgeS000G022082Y ^ 2 = q11EdgeS000G022082P01LogArgument := by
  have hBridge1 : q11EdgeS000G022082P01U = N3.frac (5078108892780613390183) (2500744682443615022500) := rfl
  have hInt2 : (2500744682443615022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500744682443615022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5078108892780613390183 : Int) * (5078108892780613390183 : Int) * (6253723966770016940941164978187675506250000 : Int) = (25787189926937547260414472879404996600773489 : Int) * 2500744682443615022500 * 2500744682443615022500 := rfl
  have hBridge6 : (q11EdgeS000G022082P01U * q11EdgeS000G022082P01U) = N3.frac (25787189926937547260414472879404996600773489) (6253723966770016940941164978187675506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P01U ^ 2) = (q11EdgeS000G022082P01U * q11EdgeS000G022082P01U) := pow_two q11EdgeS000G022082P01U
  have hBridge8 : (q11EdgeS000G022082P01U ^ 2) = N3.frac (25787189926937547260414472879404996600773489) (6253723966770016940941164978187675506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt10 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000595834683202710550586396510028081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39523103130000000 : Int) * (39523103130000000 : Int) * (1000595834683202710550586396510028081 : Int) = (1562075681024615796900000000000000 : Int) * 1000297872977446009 * 1000297872977446009 := rfl
  have hBridge14 : (q11EdgeS000G022082Y * q11EdgeS000G022082Y) = N3.frac (1562075681024615796900000000000000) (1000595834683202710550586396510028081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G022082Y ^ 2) = (q11EdgeS000G022082Y * q11EdgeS000G022082Y) := pow_two q11EdgeS000G022082Y
  have hBridge16 : (q11EdgeS000G022082Y ^ 2) = N3.frac (1562075681024615796900000000000000) (1000595834683202710550586396510028081) := hBridge15.trans hBridge14
  have hInt17 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000595834683202710550586396510028081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25787189926937547260414472879404996600773489 : Int) * 1000595834683202710550586396510028081 + (1562075681024615796900000000000000 : Int) * 6253723966770016940941164978187675506250000) * (6253723966770016940941164978187675506250000 : Int) = (25796952899943951109145097879404996600773489 : Int) * 6253723966770016940941164978187675506250000 * 1000595834683202710550586396510028081 := rfl
  have hBridge21 : ((q11EdgeS000G022082P01U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = N3.frac (25796952899943951109145097879404996600773489) (6253723966770016940941164978187675506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G022082P01LogArgument = N3.frac (25796952899943951109145097879404996600773489) (6253723966770016940941164978187675506250000) := rfl
  have hInt23 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25796952899943951109145097879404996600773489 : Int) * 6253723966770016940941164978187675506250000 = (25796952899943951109145097879404996600773489 : Int) * 6253723966770016940941164978187675506250000 := rfl
  have hBridge26 : ((q11EdgeS000G022082P01U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = q11EdgeS000G022082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G022082P01AtanArgument_exact : q11EdgeS000G022082P01U / q11EdgeS000G022082Y = q11EdgeS000G022082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G022082P01U = N3.frac (5078108892780613390183) (2500744682443615022500) := rfl
  have hBridge2 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt3 : (2500744682443615022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14115393975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (39523103130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5078108892780613390183 : Int) * 1000297872977446009 * (14115393975000000000 : Int) = (725444127540087627169 : Int) * 2500744682443615022500 * (39523103130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G022082P01U / q11EdgeS000G022082Y) = N3.frac (725444127540087627169) (14115393975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G022082P01AtanArgument = N3.frac (725444127540087627169) (14115393975000000000) := rfl
  have hInt10 : (14115393975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14115393975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (725444127540087627169 : Int) * 14115393975000000000 = (725444127540087627169 : Int) * 14115393975000000000 := rfl
  have hBridge13 : (q11EdgeS000G022082P01U / q11EdgeS000G022082Y) = q11EdgeS000G022082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G022082P01LogK : Int := 2
def q11EdgeS000G022082P01LogDown : Rat := ((283471594539 : Rat) / 274877906944)
def q11EdgeS000G022082P01LogUp : Rat := ((1133886378157 : Rat) / 1099511627776)
def q11EdgeS000G022082P01LogY : Rat := ((8593687595 : Rat) / 558349501483)
theorem q11EdgeS000G022082P01LogK_exact : logRed q11EdgeS000G022082P01LogArgument = q11EdgeS000G022082P01LogK := by
  have hBridge1 : q11EdgeS000G022082P01LogArgument = N3.frac (25796952899943951109145097879404996600773489) (6253723966770016940941164978187675506250000) := rfl
  have hInt2 : (6253723966770016940941164978187675506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2331210427508454151496594593990578886512591 : Int) * 25796952899943951109145097879404996600773489 + (9616370328758611261616370705624147655715734 : Int) * 6253723966770016940941164978187675506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G022082P01LogArgument.num = (25796952899943951109145097879404996600773489 : Int) ∧ q11EdgeS000G022082P01LogArgument.den = (6253723966770016940941164978187675506250000 : Nat) := N3.canonical hInt2 (-2331210427508454151496594593990578886512591) (9616370328758611261616370705624147655715734) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25796952899943951109145097879404996600773489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25796952899943951109145097879404996600773489 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25796952899943951109145097879404996600773489 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6253723966770016940941164978187675506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6253723966770016940941164978187675506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6253723966770016940941164978187675506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25796952899943951109145097879404996600773489 : Int) * 1 * (25014895867080067763764659912750702025000000 : Int) = (25796952899943951109145097879404996600773489 : Int) * 6253723966770016940941164978187675506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G022082P01LogArgument / pow2z (2 : Int)) = N3.frac (25796952899943951109145097879404996600773489) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25014895867080067763764659912750702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25014895867080067763764659912750702024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25796952899943951109145097879404996600773489 : Int) * 3 ≤ (4 : Int) * 25014895867080067763764659912750702025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22668724768488417727623346012787818297679533 rfl
  have hBridge42 : (q11EdgeS000G022082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25014895867080067763764659912750702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25014895867080067763764659912750702024999999 rfl
  have hInt45 : (2 : Int) * 25014895867080067763764659912750702025000000 ≤ (25796952899943951109145097879404996600773489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27361066965671717799905973812713585752320467 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G022082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G022082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G022082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25796952899943951109145097879404996600773489 : Int) - (Nat.log2 6253723966770016940941164978187675506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G022082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G022082P01LogDown_exact : rdn (q11EdgeS000G022082P01LogArgument / pow2z q11EdgeS000G022082P01LogK) = q11EdgeS000G022082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G022082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P01LogArgument = N3.frac (25796952899943951109145097879404996600773489) (6253723966770016940941164978187675506250000) := rfl
  have hInt10 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25796952899943951109145097879404996600773489 : Int) * 1 * (25014895867080067763764659912750702025000000 : Int) = (25796952899943951109145097879404996600773489 : Int) * 6253723966770016940941164978187675506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P01LogArgument / pow2z q11EdgeS000G022082P01LogK) = N3.frac (25796952899943951109145097879404996600773489) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25014895867080067763764659912750702025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133886378156 : Int) * 25014895867080067763764659912750702025000000 ≤ (25796952899943951109145097879404996600773489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5266115266926765137457076390580745156830464 rfl
  have hInt18 : (25796952899943951109145097879404996600773489 : Int) * 1099511627776 < ((1133886378156 : Int)+1) * 25014895867080067763764659912750702025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19748780600153302626307583522169956868169535 rfl
  have hBridge19 : (rdn (q11EdgeS000G022082P01LogArgument / pow2z q11EdgeS000G022082P01LogK)) = N3.frac (1133886378156) 1099511627776 := root129_rdn_cert (1133886378156 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P01LogDown = N3.frac (283471594539) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133886378156 : Int) * 274877906944 = (283471594539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G022082P01LogArgument / pow2z q11EdgeS000G022082P01LogK)) = q11EdgeS000G022082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P01LogUp_exact : rup (q11EdgeS000G022082P01LogArgument / pow2z q11EdgeS000G022082P01LogK) = q11EdgeS000G022082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G022082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P01LogArgument = N3.frac (25796952899943951109145097879404996600773489) (6253723966770016940941164978187675506250000) := rfl
  have hInt10 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25014895867080067763764659912750702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25796952899943951109145097879404996600773489 : Int) * 1 * (25014895867080067763764659912750702025000000 : Int) = (25796952899943951109145097879404996600773489 : Int) * 6253723966770016940941164978187675506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P01LogArgument / pow2z q11EdgeS000G022082P01LogK) = N3.frac (25796952899943951109145097879404996600773489) (25014895867080067763764659912750702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25014895867080067763764659912750702025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133886378157 : Int)-1) * 25014895867080067763764659912750702025000000 < (25796952899943951109145097879404996600773489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5266115266926765137457076390580745156830463 rfl
  have hInt18 : (25796952899943951109145097879404996600773489 : Int) * 1099511627776 ≤ (1133886378157 : Int) * 25014895867080067763764659912750702025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19748780600153302626307583522169956868169536 rfl
  have hBridge19 : (rup (q11EdgeS000G022082P01LogArgument / pow2z q11EdgeS000G022082P01LogK)) = N3.frac (1133886378157) 1099511627776 := root129_rup_cert (1133886378157 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P01LogUp = N3.frac (1133886378157) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133886378157 : Int) * 1099511627776 = (1133886378157 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G022082P01LogArgument / pow2z q11EdgeS000G022082P01LogK)) = q11EdgeS000G022082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P01LogY_exact : logCoordinate q11EdgeS000G022082P01LogDown = q11EdgeS000G022082P01LogY := by
  have hBridge1 : q11EdgeS000G022082P01LogDown = N3.frac (283471594539) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((283471594539 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (8593687595 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G022082P01LogDown - (1 : Rat)) = N3.frac (8593687595) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((283471594539 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (558349501483 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G022082P01LogDown + (1 : Rat)) = N3.frac (558349501483) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8593687595 : Int) * 274877906944 * (558349501483 : Int) = (8593687595 : Int) * 274877906944 * (558349501483 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G022082P01LogDown - (1 : Rat)) / (q11EdgeS000G022082P01LogDown + (1 : Rat))) = N3.frac (8593687595) (558349501483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G022082P01LogDown = ((q11EdgeS000G022082P01LogDown - (1 : Rat)) / (q11EdgeS000G022082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G022082P01LogDown = N3.frac (8593687595) (558349501483) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G022082P01LogY = N3.frac (8593687595) (558349501483) := rfl
  have hInt23 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8593687595 : Int) * 558349501483 = (8593687595 : Int) * 558349501483 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G022082P01LogDown = q11EdgeS000G022082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G022082P01LogH0 : Rat := ((2040933520656420855180607224806044586039269475500707163461758054256920715702440330209330113242744482326961587543729435932 : Rat) / 2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157)
def q11EdgeS000G022082P01LogH1 : Rat := ((2182341823241461029738641931975142168012522702291378803982259811898712374491959338436781947139431 : Rat) / 6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613)
def q11EdgeS000G022082P01LogH2 : Rat := ((21001171621440217962236588793856016312086068535179993037648072450725316192 : Rat) / 104988090093366772559936793347753401131648561912386843597863405964854881585)
def q11EdgeS000G022082P01LogH3 : Rat := ((9623648483145099471447359448043243637847755369279 : Rat) / 67353127309030637373922775491322049471288187126053)
def q11EdgeS000G022082P01LogH4 : Rat := ((3429960487067784923148404 : Rat) / 30863662414825147300729611)
def q11EdgeS000G022082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P01LogP1 : Rat := ((73851466480456884025 : Rat) / 311754165806314619199289)
def q11EdgeS000G022082P01LogP2 : Rat := ((5454039101314046700915278707012300200625 : Rat) / 97190659897591107321677886711864429251498105521)
def q11EdgeS000G022082P01LogP3 : Rat := ((402788785873795507222915035196528772933811037990169857515625 : Rat) / 30299593100538751099548858109019740586334361302276145338488717450174569)
def q11EdgeS000G022082P01LogP4 : Rat := ((29746542518662534173762590443071386880190483862591346447447932478685415250390625 : Rat) / 9446024371329224271936993533462763960946584196636874511182314961561568837828122098652050681441)
def q11EdgeS000G022082P01LogP5 : Rat := ((2196825787726491637041242619814463578145556283593299369135606348290018721197894068322144851572265625 : Rat) / 2944837448069859796910977094965342646106538743972561304319192134406979601355655007273616235312357235458058814232695449)
def q11EdgeS000G022082P01LogP6 : Rat := ((162238806025686287149071930813035482779739787311542966103035526884016159506341034853949957011052396638763114297119140625 : Rat) / 918065342058215488197306241293132262887133275345708423694240951630435925811293124302344564430082678394584894371426429777123776333088574335761)
theorem q11EdgeS000G022082P01LogH6_exact : hsum (q11EdgeS000G022082P01LogY ^ 2) 6 0 = q11EdgeS000G022082P01LogH6 := by
  have hBridge1 : q11EdgeS000G022082P01LogY = N3.frac (8593687595) (558349501483) := rfl
  have hInt2 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8593687595 : Int) * (8593687595 : Int) * (311754165806314619199289 : Int) = (73851466480456884025 : Int) * 558349501483 * 558349501483 := rfl
  have hBridge6 : (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) = N3.frac (73851466480456884025) (311754165806314619199289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P01LogY ^ 2) = (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) := pow_two q11EdgeS000G022082P01LogY
  have hBridge8 : (q11EdgeS000G022082P01LogY ^ 2) = N3.frac (73851466480456884025) (311754165806314619199289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G022082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G022082P01LogH5_exact : hsum (q11EdgeS000G022082P01LogY ^ 2) 5 1 = q11EdgeS000G022082P01LogH5 := by
  have hBridge1 : q11EdgeS000G022082P01LogY = N3.frac (8593687595) (558349501483) := rfl
  have hInt2 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8593687595 : Int) * (8593687595 : Int) * (311754165806314619199289 : Int) = (73851466480456884025 : Int) * 558349501483 * 558349501483 := rfl
  have hBridge6 : (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) = N3.frac (73851466480456884025) (311754165806314619199289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P01LogY ^ 2) = (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) := pow_two q11EdgeS000G022082P01LogY
  have hBridge8 : (q11EdgeS000G022082P01LogY ^ 2) = N3.frac (73851466480456884025) (311754165806314619199289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73851466480456884025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 311754165806314619199289 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH6)) = q11EdgeS000G022082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P01LogY ^ 2) 5 0 q11EdgeS000G022082P01LogH6 q11EdgeS000G022082P01LogH5 q11EdgeS000G022082P01LogH6_exact hBridge32
theorem q11EdgeS000G022082P01LogH4_exact : hsum (q11EdgeS000G022082P01LogY ^ 2) 4 2 = q11EdgeS000G022082P01LogH4 := by
  have hBridge1 : q11EdgeS000G022082P01LogY = N3.frac (8593687595) (558349501483) := rfl
  have hInt2 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8593687595 : Int) * (8593687595 : Int) * (311754165806314619199289 : Int) = (73851466480456884025 : Int) * 558349501483 * 558349501483 := rfl
  have hBridge6 : (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) = N3.frac (73851466480456884025) (311754165806314619199289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P01LogY ^ 2) = (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) := pow_two q11EdgeS000G022082P01LogY
  have hBridge8 : (q11EdgeS000G022082P01LogY ^ 2) = N3.frac (73851466480456884025) (311754165806314619199289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P01LogH4 = N3.frac (3429960487067784923148404) (30863662414825147300729611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3429295823869460811192179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73851466480456884025 : Int) * (1 : Int) * (3429295823869460811192179 : Int) = (73851466480456884025 : Int) * 311754165806314619199289 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH5) = N3.frac (73851466480456884025) (3429295823869460811192179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3429295823869460811192179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30863662414825147300729611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3429295823869460811192179 + (73851466480456884025 : Int) * 9) * (30863662414825147300729611 : Int) = (3429960487067784923148404 : Int) * 9 * 3429295823869460811192179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH5)) = N3.frac (3429960487067784923148404) (30863662414825147300729611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30863662414825147300729611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30863662414825147300729611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3429960487067784923148404 : Int) * 30863662414825147300729611 = (3429960487067784923148404 : Int) * 30863662414825147300729611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH5)) = q11EdgeS000G022082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P01LogY ^ 2) 4 1 q11EdgeS000G022082P01LogH5 q11EdgeS000G022082P01LogH4 q11EdgeS000G022082P01LogH5_exact hBridge32
theorem q11EdgeS000G022082P01LogH3_exact : hsum (q11EdgeS000G022082P01LogY ^ 2) 3 3 = q11EdgeS000G022082P01LogH3 := by
  have hBridge1 : q11EdgeS000G022082P01LogY = N3.frac (8593687595) (558349501483) := rfl
  have hInt2 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8593687595 : Int) * (8593687595 : Int) * (311754165806314619199289 : Int) = (73851466480456884025 : Int) * 558349501483 * 558349501483 := rfl
  have hBridge6 : (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) = N3.frac (73851466480456884025) (311754165806314619199289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P01LogY ^ 2) = (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) := pow_two q11EdgeS000G022082P01LogY
  have hBridge8 : (q11EdgeS000G022082P01LogY ^ 2) = N3.frac (73851466480456884025) (311754165806314619199289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P01LogH3 = N3.frac (9623648483145099471447359448043243637847755369279) (67353127309030637373922775491322049471288187126053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P01LogH4 = N3.frac (3429960487067784923148404) (30863662414825147300729611) := rfl
  have hInt19 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30863662414825147300729611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9621875329861519624846110784474578495898312446579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73851466480456884025 : Int) * (3429960487067784923148404 : Int) * (9621875329861519624846110784474578495898312446579 : Int) = (253307611939978085892666224095020278491846100 : Int) * 311754165806314619199289 * 30863662414825147300729611 := rfl
  have hBridge23 : ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH4) = N3.frac (253307611939978085892666224095020278491846100) (9621875329861519624846110784474578495898312446579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9621875329861519624846110784474578495898312446579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67353127309030637373922775491322049471288187126053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9621875329861519624846110784474578495898312446579 + (253307611939978085892666224095020278491846100 : Int) * 7) * (67353127309030637373922775491322049471288187126053 : Int) = (9623648483145099471447359448043243637847755369279 : Int) * 7 * 9621875329861519624846110784474578495898312446579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH4)) = N3.frac (9623648483145099471447359448043243637847755369279) (67353127309030637373922775491322049471288187126053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67353127309030637373922775491322049471288187126053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67353127309030637373922775491322049471288187126053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9623648483145099471447359448043243637847755369279 : Int) * 67353127309030637373922775491322049471288187126053 = (9623648483145099471447359448043243637847755369279 : Int) * 67353127309030637373922775491322049471288187126053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH4)) = q11EdgeS000G022082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P01LogY ^ 2) 3 2 q11EdgeS000G022082P01LogH4 q11EdgeS000G022082P01LogH3 q11EdgeS000G022082P01LogH4_exact hBridge32
theorem q11EdgeS000G022082P01LogH2_exact : hsum (q11EdgeS000G022082P01LogY ^ 2) 2 4 = q11EdgeS000G022082P01LogH2 := by
  have hBridge1 : q11EdgeS000G022082P01LogY = N3.frac (8593687595) (558349501483) := rfl
  have hInt2 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8593687595 : Int) * (8593687595 : Int) * (311754165806314619199289 : Int) = (73851466480456884025 : Int) * 558349501483 * 558349501483 := rfl
  have hBridge6 : (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) = N3.frac (73851466480456884025) (311754165806314619199289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P01LogY ^ 2) = (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) := pow_two q11EdgeS000G022082P01LogY
  have hBridge8 : (q11EdgeS000G022082P01LogY ^ 2) = N3.frac (73851466480456884025) (311754165806314619199289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P01LogH2 = N3.frac (21001171621440217962236588793856016312086068535179993037648072450725316192) (104988090093366772559936793347753401131648561912386843597863405964854881585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P01LogH3 = N3.frac (9623648483145099471447359448043243637847755369279) (67353127309030637373922775491322049471288187126053) := rfl
  have hInt19 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67353127309030637373922775491322049471288187126053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20997618018673354511987358669550680226329712382477368719572681192970976317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73851466480456884025 : Int) * (9623648483145099471447359448043243637847755369279 : Int) * (20997618018673354511987358669550680226329712382477368719572681192970976317 : Int) = (710720553372690049846024861067217151271230540524863615078251550867975 : Int) * 311754165806314619199289 * 67353127309030637373922775491322049471288187126053 := rfl
  have hBridge23 : ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH3) = N3.frac (710720553372690049846024861067217151271230540524863615078251550867975) (20997618018673354511987358669550680226329712382477368719572681192970976317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20997618018673354511987358669550680226329712382477368719572681192970976317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104988090093366772559936793347753401131648561912386843597863405964854881585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20997618018673354511987358669550680226329712382477368719572681192970976317 + (710720553372690049846024861067217151271230540524863615078251550867975 : Int) * 5) * (104988090093366772559936793347753401131648561912386843597863405964854881585 : Int) = (21001171621440217962236588793856016312086068535179993037648072450725316192 : Int) * 5 * 20997618018673354511987358669550680226329712382477368719572681192970976317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH3)) = N3.frac (21001171621440217962236588793856016312086068535179993037648072450725316192) (104988090093366772559936793347753401131648561912386843597863405964854881585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104988090093366772559936793347753401131648561912386843597863405964854881585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104988090093366772559936793347753401131648561912386843597863405964854881585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21001171621440217962236588793856016312086068535179993037648072450725316192 : Int) * 104988090093366772559936793347753401131648561912386843597863405964854881585 = (21001171621440217962236588793856016312086068535179993037648072450725316192 : Int) * 104988090093366772559936793347753401131648561912386843597863405964854881585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH3)) = q11EdgeS000G022082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P01LogY ^ 2) 2 3 q11EdgeS000G022082P01LogH3 q11EdgeS000G022082P01LogH2 q11EdgeS000G022082P01LogH3_exact hBridge32
theorem q11EdgeS000G022082P01LogH1_exact : hsum (q11EdgeS000G022082P01LogY ^ 2) 1 5 = q11EdgeS000G022082P01LogH1 := by
  have hBridge1 : q11EdgeS000G022082P01LogY = N3.frac (8593687595) (558349501483) := rfl
  have hInt2 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8593687595 : Int) * (8593687595 : Int) * (311754165806314619199289 : Int) = (73851466480456884025 : Int) * 558349501483 * 558349501483 := rfl
  have hBridge6 : (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) = N3.frac (73851466480456884025) (311754165806314619199289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P01LogY ^ 2) = (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) := pow_two q11EdgeS000G022082P01LogY
  have hBridge8 : (q11EdgeS000G022082P01LogY ^ 2) = N3.frac (73851466480456884025) (311754165806314619199289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P01LogH1 = N3.frac (2182341823241461029738641931975142168012522702291378803982259811898712374491959338436781947139431) (6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P01LogH2 = N3.frac (21001171621440217962236588793856016312086068535179993037648072450725316192) (104988090093366772559936793347753401131648561912386843597863405964854881585) := rfl
  have hInt19 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104988090093366772559936793347753401131648561912386843597863405964854881585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73851466480456884025 : Int) * (21001171621440217962236588793856016312086068535179993037648072450725316192 : Int) * (6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613 : Int) = (310193464410222921196425745243693033861752868260791899145055777989972953663133648158239726560 : Int) * 311754165806314619199289 * 104988090093366772559936793347753401131648561912386843597863405964854881585 := rfl
  have hBridge23 : ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH2) = N3.frac (310193464410222921196425745243693033861752868260791899145055777989972953663133648158239726560) (6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613 + (310193464410222921196425745243693033861752868260791899145055777989972953663133648158239726560 : Int) * 3) * (6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613 : Int) = (2182341823241461029738641931975142168012522702291378803982259811898712374491959338436781947139431 : Int) * 3 * 6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH2)) = N3.frac (2182341823241461029738641931975142168012522702291378803982259811898712374491959338436781947139431) (6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2182341823241461029738641931975142168012522702291378803982259811898712374491959338436781947139431 : Int) * 6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613 = (2182341823241461029738641931975142168012522702291378803982259811898712374491959338436781947139431 : Int) * 6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH2)) = q11EdgeS000G022082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P01LogY ^ 2) 1 4 q11EdgeS000G022082P01LogH2 q11EdgeS000G022082P01LogH1 q11EdgeS000G022082P01LogH2_exact hBridge32
theorem q11EdgeS000G022082P01LogH0_exact : hsum (q11EdgeS000G022082P01LogY ^ 2) 0 6 = q11EdgeS000G022082P01LogH0 := by
  have hBridge1 : q11EdgeS000G022082P01LogY = N3.frac (8593687595) (558349501483) := rfl
  have hInt2 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8593687595 : Int) * (8593687595 : Int) * (311754165806314619199289 : Int) = (73851466480456884025 : Int) * 558349501483 * 558349501483 := rfl
  have hBridge6 : (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) = N3.frac (73851466480456884025) (311754165806314619199289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P01LogY ^ 2) = (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) := pow_two q11EdgeS000G022082P01LogY
  have hBridge8 : (q11EdgeS000G022082P01LogY ^ 2) = N3.frac (73851466480456884025) (311754165806314619199289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P01LogH0 = N3.frac (2040933520656420855180607224806044586039269475500707163461758054256920715702440330209330113242744482326961587543729435932) (2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P01LogH1 = N3.frac (2182341823241461029738641931975142168012522702291378803982259811898712374491959338436781947139431) (6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613) := rfl
  have hInt19 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73851466480456884025 : Int) * (2182341823241461029738641931975142168012522702291378803982259811898712374491959338436781947139431 : Int) * (2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157 : Int) = (161169144008015921300097995062132287438125927722179568557905112883851962971410168714062171280918154526829280471489775 : Int) * 311754165806314619199289 * 6546094889331152420452336518689695424935982848269354036249344268362167204614888614365871122238613 := rfl
  have hBridge23 : ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH1) = N3.frac (161169144008015921300097995062132287438125927722179568557905112883851962971410168714062171280918154526829280471489775) (2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157 + (161169144008015921300097995062132287438125927722179568557905112883851962971410168714062171280918154526829280471489775 : Int) * 1) * (2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157 : Int) = (2040933520656420855180607224806044586039269475500707163461758054256920715702440330209330113242744482326961587543729435932 : Int) * 1 * 2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH1)) = N3.frac (2040933520656420855180607224806044586039269475500707163461758054256920715702440330209330113242744482326961587543729435932) (2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2040933520656420855180607224806044586039269475500707163461758054256920715702440330209330113242744482326961587543729435932 : Int) * 2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157 = (2040933520656420855180607224806044586039269475500707163461758054256920715702440330209330113242744482326961587543729435932 : Int) * 2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P01LogY ^ 2) * q11EdgeS000G022082P01LogH1)) = q11EdgeS000G022082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P01LogY ^ 2) 0 5 q11EdgeS000G022082P01LogH1 q11EdgeS000G022082P01LogH0 q11EdgeS000G022082P01LogH1_exact hBridge32
theorem q11EdgeS000G022082P01LogP0_exact : (q11EdgeS000G022082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P01LogP0 := by
  have hBridge1 : q11EdgeS000G022082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G022082P01LogP1_exact : (q11EdgeS000G022082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P01LogP1 := by
  have hBridge1 : q11EdgeS000G022082P01LogP1 = N3.frac (73851466480456884025) (311754165806314619199289) := rfl
  have hBridge2 : q11EdgeS000G022082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P01LogY = N3.frac (8593687595) (558349501483) := rfl
  have hInt4 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8593687595 : Int) * (8593687595 : Int) * (311754165806314619199289 : Int) = (73851466480456884025 : Int) * 558349501483 * 558349501483 := rfl
  have hBridge8 : (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) = N3.frac (73851466480456884025) (311754165806314619199289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P01LogY ^ 2) = (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) := pow_two q11EdgeS000G022082P01LogY
  have hBridge10 : (q11EdgeS000G022082P01LogY ^ 2) = N3.frac (73851466480456884025) (311754165806314619199289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (73851466480456884025 : Int) * (311754165806314619199289 : Int) = (73851466480456884025 : Int) * 1 * 311754165806314619199289 := rfl
  have hBridge15 : (q11EdgeS000G022082P01LogP0 * (q11EdgeS000G022082P01LogY ^ 2)) = N3.frac (73851466480456884025) (311754165806314619199289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73851466480456884025 : Int) * 311754165806314619199289 = (73851466480456884025 : Int) * 311754165806314619199289 := rfl
  have hBridge19 : (q11EdgeS000G022082P01LogP0 * (q11EdgeS000G022082P01LogY ^ 2)) = q11EdgeS000G022082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P01LogY ^ 2) 0 q11EdgeS000G022082P01LogP0 q11EdgeS000G022082P01LogP1 q11EdgeS000G022082P01LogP0_exact hBridge19
theorem q11EdgeS000G022082P01LogP2_exact : (q11EdgeS000G022082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P01LogP2 := by
  have hBridge1 : q11EdgeS000G022082P01LogP2 = N3.frac (5454039101314046700915278707012300200625) (97190659897591107321677886711864429251498105521) := rfl
  have hBridge2 : q11EdgeS000G022082P01LogP1 = N3.frac (73851466480456884025) (311754165806314619199289) := rfl
  have hBridge3 : q11EdgeS000G022082P01LogY = N3.frac (8593687595) (558349501483) := rfl
  have hInt4 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8593687595 : Int) * (8593687595 : Int) * (311754165806314619199289 : Int) = (73851466480456884025 : Int) * 558349501483 * 558349501483 := rfl
  have hBridge8 : (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) = N3.frac (73851466480456884025) (311754165806314619199289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P01LogY ^ 2) = (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) := pow_two q11EdgeS000G022082P01LogY
  have hBridge10 : (q11EdgeS000G022082P01LogY ^ 2) = N3.frac (73851466480456884025) (311754165806314619199289) := hBridge9.trans hBridge8
  have hInt11 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97190659897591107321677886711864429251498105521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73851466480456884025 : Int) * (73851466480456884025 : Int) * (97190659897591107321677886711864429251498105521 : Int) = (5454039101314046700915278707012300200625 : Int) * 311754165806314619199289 * 311754165806314619199289 := rfl
  have hBridge15 : (q11EdgeS000G022082P01LogP1 * (q11EdgeS000G022082P01LogY ^ 2)) = N3.frac (5454039101314046700915278707012300200625) (97190659897591107321677886711864429251498105521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97190659897591107321677886711864429251498105521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97190659897591107321677886711864429251498105521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5454039101314046700915278707012300200625 : Int) * 97190659897591107321677886711864429251498105521 = (5454039101314046700915278707012300200625 : Int) * 97190659897591107321677886711864429251498105521 := rfl
  have hBridge19 : (q11EdgeS000G022082P01LogP1 * (q11EdgeS000G022082P01LogY ^ 2)) = q11EdgeS000G022082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P01LogY ^ 2) 1 q11EdgeS000G022082P01LogP1 q11EdgeS000G022082P01LogP2 q11EdgeS000G022082P01LogP1_exact hBridge19
theorem q11EdgeS000G022082P01LogP3_exact : (q11EdgeS000G022082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P01LogP3 := by
  have hBridge1 : q11EdgeS000G022082P01LogP3 = N3.frac (402788785873795507222915035196528772933811037990169857515625) (30299593100538751099548858109019740586334361302276145338488717450174569) := rfl
  have hBridge2 : q11EdgeS000G022082P01LogP2 = N3.frac (5454039101314046700915278707012300200625) (97190659897591107321677886711864429251498105521) := rfl
  have hBridge3 : q11EdgeS000G022082P01LogY = N3.frac (8593687595) (558349501483) := rfl
  have hInt4 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8593687595 : Int) * (8593687595 : Int) * (311754165806314619199289 : Int) = (73851466480456884025 : Int) * 558349501483 * 558349501483 := rfl
  have hBridge8 : (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) = N3.frac (73851466480456884025) (311754165806314619199289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P01LogY ^ 2) = (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) := pow_two q11EdgeS000G022082P01LogY
  have hBridge10 : (q11EdgeS000G022082P01LogY ^ 2) = N3.frac (73851466480456884025) (311754165806314619199289) := hBridge9.trans hBridge8
  have hInt11 : (97190659897591107321677886711864429251498105521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30299593100538751099548858109019740586334361302276145338488717450174569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5454039101314046700915278707012300200625 : Int) * (73851466480456884025 : Int) * (30299593100538751099548858109019740586334361302276145338488717450174569 : Int) = (402788785873795507222915035196528772933811037990169857515625 : Int) * 97190659897591107321677886711864429251498105521 * 311754165806314619199289 := rfl
  have hBridge15 : (q11EdgeS000G022082P01LogP2 * (q11EdgeS000G022082P01LogY ^ 2)) = N3.frac (402788785873795507222915035196528772933811037990169857515625) (30299593100538751099548858109019740586334361302276145338488717450174569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30299593100538751099548858109019740586334361302276145338488717450174569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30299593100538751099548858109019740586334361302276145338488717450174569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (402788785873795507222915035196528772933811037990169857515625 : Int) * 30299593100538751099548858109019740586334361302276145338488717450174569 = (402788785873795507222915035196528772933811037990169857515625 : Int) * 30299593100538751099548858109019740586334361302276145338488717450174569 := rfl
  have hBridge19 : (q11EdgeS000G022082P01LogP2 * (q11EdgeS000G022082P01LogY ^ 2)) = q11EdgeS000G022082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P01LogY ^ 2) 2 q11EdgeS000G022082P01LogP2 q11EdgeS000G022082P01LogP3 q11EdgeS000G022082P01LogP2_exact hBridge19
theorem q11EdgeS000G022082P01LogP4_exact : (q11EdgeS000G022082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P01LogP4 := by
  have hBridge1 : q11EdgeS000G022082P01LogP4 = N3.frac (29746542518662534173762590443071386880190483862591346447447932478685415250390625) (9446024371329224271936993533462763960946584196636874511182314961561568837828122098652050681441) := rfl
  have hBridge2 : q11EdgeS000G022082P01LogP3 = N3.frac (402788785873795507222915035196528772933811037990169857515625) (30299593100538751099548858109019740586334361302276145338488717450174569) := rfl
  have hBridge3 : q11EdgeS000G022082P01LogY = N3.frac (8593687595) (558349501483) := rfl
  have hInt4 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8593687595 : Int) * (8593687595 : Int) * (311754165806314619199289 : Int) = (73851466480456884025 : Int) * 558349501483 * 558349501483 := rfl
  have hBridge8 : (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) = N3.frac (73851466480456884025) (311754165806314619199289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P01LogY ^ 2) = (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) := pow_two q11EdgeS000G022082P01LogY
  have hBridge10 : (q11EdgeS000G022082P01LogY ^ 2) = N3.frac (73851466480456884025) (311754165806314619199289) := hBridge9.trans hBridge8
  have hInt11 : (30299593100538751099548858109019740586334361302276145338488717450174569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9446024371329224271936993533462763960946584196636874511182314961561568837828122098652050681441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (402788785873795507222915035196528772933811037990169857515625 : Int) * (73851466480456884025 : Int) * (9446024371329224271936993533462763960946584196636874511182314961561568837828122098652050681441 : Int) = (29746542518662534173762590443071386880190483862591346447447932478685415250390625 : Int) * 30299593100538751099548858109019740586334361302276145338488717450174569 * 311754165806314619199289 := rfl
  have hBridge15 : (q11EdgeS000G022082P01LogP3 * (q11EdgeS000G022082P01LogY ^ 2)) = N3.frac (29746542518662534173762590443071386880190483862591346447447932478685415250390625) (9446024371329224271936993533462763960946584196636874511182314961561568837828122098652050681441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9446024371329224271936993533462763960946584196636874511182314961561568837828122098652050681441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9446024371329224271936993533462763960946584196636874511182314961561568837828122098652050681441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29746542518662534173762590443071386880190483862591346447447932478685415250390625 : Int) * 9446024371329224271936993533462763960946584196636874511182314961561568837828122098652050681441 = (29746542518662534173762590443071386880190483862591346447447932478685415250390625 : Int) * 9446024371329224271936993533462763960946584196636874511182314961561568837828122098652050681441 := rfl
  have hBridge19 : (q11EdgeS000G022082P01LogP3 * (q11EdgeS000G022082P01LogY ^ 2)) = q11EdgeS000G022082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P01LogY ^ 2) 3 q11EdgeS000G022082P01LogP3 q11EdgeS000G022082P01LogP4 q11EdgeS000G022082P01LogP3_exact hBridge19
theorem q11EdgeS000G022082P01LogP5_exact : (q11EdgeS000G022082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P01LogP5 := by
  have hBridge1 : q11EdgeS000G022082P01LogP5 = N3.frac (2196825787726491637041242619814463578145556283593299369135606348290018721197894068322144851572265625) (2944837448069859796910977094965342646106538743972561304319192134406979601355655007273616235312357235458058814232695449) := rfl
  have hBridge2 : q11EdgeS000G022082P01LogP4 = N3.frac (29746542518662534173762590443071386880190483862591346447447932478685415250390625) (9446024371329224271936993533462763960946584196636874511182314961561568837828122098652050681441) := rfl
  have hBridge3 : q11EdgeS000G022082P01LogY = N3.frac (8593687595) (558349501483) := rfl
  have hInt4 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8593687595 : Int) * (8593687595 : Int) * (311754165806314619199289 : Int) = (73851466480456884025 : Int) * 558349501483 * 558349501483 := rfl
  have hBridge8 : (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) = N3.frac (73851466480456884025) (311754165806314619199289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P01LogY ^ 2) = (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) := pow_two q11EdgeS000G022082P01LogY
  have hBridge10 : (q11EdgeS000G022082P01LogY ^ 2) = N3.frac (73851466480456884025) (311754165806314619199289) := hBridge9.trans hBridge8
  have hInt11 : (9446024371329224271936993533462763960946584196636874511182314961561568837828122098652050681441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2944837448069859796910977094965342646106538743972561304319192134406979601355655007273616235312357235458058814232695449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29746542518662534173762590443071386880190483862591346447447932478685415250390625 : Int) * (73851466480456884025 : Int) * (2944837448069859796910977094965342646106538743972561304319192134406979601355655007273616235312357235458058814232695449 : Int) = (2196825787726491637041242619814463578145556283593299369135606348290018721197894068322144851572265625 : Int) * 9446024371329224271936993533462763960946584196636874511182314961561568837828122098652050681441 * 311754165806314619199289 := rfl
  have hBridge15 : (q11EdgeS000G022082P01LogP4 * (q11EdgeS000G022082P01LogY ^ 2)) = N3.frac (2196825787726491637041242619814463578145556283593299369135606348290018721197894068322144851572265625) (2944837448069859796910977094965342646106538743972561304319192134406979601355655007273616235312357235458058814232695449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2944837448069859796910977094965342646106538743972561304319192134406979601355655007273616235312357235458058814232695449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2944837448069859796910977094965342646106538743972561304319192134406979601355655007273616235312357235458058814232695449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2196825787726491637041242619814463578145556283593299369135606348290018721197894068322144851572265625 : Int) * 2944837448069859796910977094965342646106538743972561304319192134406979601355655007273616235312357235458058814232695449 = (2196825787726491637041242619814463578145556283593299369135606348290018721197894068322144851572265625 : Int) * 2944837448069859796910977094965342646106538743972561304319192134406979601355655007273616235312357235458058814232695449 := rfl
  have hBridge19 : (q11EdgeS000G022082P01LogP4 * (q11EdgeS000G022082P01LogY ^ 2)) = q11EdgeS000G022082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P01LogY ^ 2) 4 q11EdgeS000G022082P01LogP4 q11EdgeS000G022082P01LogP5 q11EdgeS000G022082P01LogP4_exact hBridge19
theorem q11EdgeS000G022082P01LogP6_exact : (q11EdgeS000G022082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P01LogP6 := by
  have hBridge1 : q11EdgeS000G022082P01LogP6 = N3.frac (162238806025686287149071930813035482779739787311542966103035526884016159506341034853949957011052396638763114297119140625) (918065342058215488197306241293132262887133275345708423694240951630435925811293124302344564430082678394584894371426429777123776333088574335761) := rfl
  have hBridge2 : q11EdgeS000G022082P01LogP5 = N3.frac (2196825787726491637041242619814463578145556283593299369135606348290018721197894068322144851572265625) (2944837448069859796910977094965342646106538743972561304319192134406979601355655007273616235312357235458058814232695449) := rfl
  have hBridge3 : q11EdgeS000G022082P01LogY = N3.frac (8593687595) (558349501483) := rfl
  have hInt4 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8593687595 : Int) * (8593687595 : Int) * (311754165806314619199289 : Int) = (73851466480456884025 : Int) * 558349501483 * 558349501483 := rfl
  have hBridge8 : (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) = N3.frac (73851466480456884025) (311754165806314619199289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P01LogY ^ 2) = (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) := pow_two q11EdgeS000G022082P01LogY
  have hBridge10 : (q11EdgeS000G022082P01LogY ^ 2) = N3.frac (73851466480456884025) (311754165806314619199289) := hBridge9.trans hBridge8
  have hInt11 : (2944837448069859796910977094965342646106538743972561304319192134406979601355655007273616235312357235458058814232695449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (918065342058215488197306241293132262887133275345708423694240951630435925811293124302344564430082678394584894371426429777123776333088574335761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2196825787726491637041242619814463578145556283593299369135606348290018721197894068322144851572265625 : Int) * (73851466480456884025 : Int) * (918065342058215488197306241293132262887133275345708423694240951630435925811293124302344564430082678394584894371426429777123776333088574335761 : Int) = (162238806025686287149071930813035482779739787311542966103035526884016159506341034853949957011052396638763114297119140625 : Int) * 2944837448069859796910977094965342646106538743972561304319192134406979601355655007273616235312357235458058814232695449 * 311754165806314619199289 := rfl
  have hBridge15 : (q11EdgeS000G022082P01LogP5 * (q11EdgeS000G022082P01LogY ^ 2)) = N3.frac (162238806025686287149071930813035482779739787311542966103035526884016159506341034853949957011052396638763114297119140625) (918065342058215488197306241293132262887133275345708423694240951630435925811293124302344564430082678394584894371426429777123776333088574335761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (918065342058215488197306241293132262887133275345708423694240951630435925811293124302344564430082678394584894371426429777123776333088574335761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (918065342058215488197306241293132262887133275345708423694240951630435925811293124302344564430082678394584894371426429777123776333088574335761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (162238806025686287149071930813035482779739787311542966103035526884016159506341034853949957011052396638763114297119140625 : Int) * 918065342058215488197306241293132262887133275345708423694240951630435925811293124302344564430082678394584894371426429777123776333088574335761 = (162238806025686287149071930813035482779739787311542966103035526884016159506341034853949957011052396638763114297119140625 : Int) * 918065342058215488197306241293132262887133275345708423694240951630435925811293124302344564430082678394584894371426429777123776333088574335761 := rfl
  have hBridge19 : (q11EdgeS000G022082P01LogP5 * (q11EdgeS000G022082P01LogY ^ 2)) = q11EdgeS000G022082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P01LogY ^ 2) 5 q11EdgeS000G022082P01LogP5 q11EdgeS000G022082P01LogP6 q11EdgeS000G022082P01LogP5_exact hBridge19
def q11EdgeS000G022082P01LogPositive : QI := ⟨((1558095123087 : Rat) / 1099511627776), ((1558095123089 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082P01LogPositive_exact : logPos q11EdgeS000G022082P01LogArgument q11EdgeS000G022082P01LogK = q11EdgeS000G022082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G022082P01LogArgument q11EdgeS000G022082P01LogK q11EdgeS000G022082P01LogDown q11EdgeS000G022082P01LogUp q11EdgeS000G022082P01LogY q11EdgeS000G022082P01LogH0 q11EdgeS000G022082P01LogP6 q11EdgeS000G022082P01LogPositive
    q11EdgeS000G022082P01LogDown_exact q11EdgeS000G022082P01LogUp_exact q11EdgeS000G022082P01LogY_exact q11EdgeS000G022082P01LogH0_exact q11EdgeS000G022082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P01LogDown = N3.frac (283471594539) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G022082P01LogUp = N3.frac (1133886378157) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082P01LogY = N3.frac (8593687595) (558349501483) := rfl
  have hBridge7 : q11EdgeS000G022082P01LogH0 = N3.frac (2040933520656420855180607224806044586039269475500707163461758054256920715702440330209330113242744482326961587543729435932) (2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157) := rfl
  have hBridge8 : q11EdgeS000G022082P01LogP6 = N3.frac (162238806025686287149071930813035482779739787311542966103035526884016159506341034853949957011052396638763114297119140625) (918065342058215488197306241293132262887133275345708423694240951630435925811293124302344564430082678394584894371426429777123776333088574335761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (283471594539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283471594538 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G022082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (558349501483 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 558349501482 rfl
  have hInt15 : (0 : Int) * 558349501483 ≤ (8593687595 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8593687595 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G022082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1139464225107245349886922745222901116621795137032367270681013087788114232031107270695850360227959749062877326726631689112199405650831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8593687595 : Int) * (2040933520656420855180607224806044586039269475500707163461758054256920715702440330209330113242744482326961587543729435932 : Int) * (1139464225107245349886922745222901116621795137032367270681013087788114232031107270695850360227959749062877326726631689112199405650831 : Int) = (17539145078684760160264875792383081640062580274472583564368947447759036497430583176947623947434118481527906528916054173605175663540 : Int) * 558349501483 * 2040772351512412839259307126810982453751831349572984983893200149144036863739468920040616051071463564172434758263257946157 := rfl
  have hBridge21 : (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogH0) = N3.frac (17539145078684760160264875792383081640062580274472583564368947447759036497430583176947623947434118481527906528916054173605175663540) (1139464225107245349886922745222901116621795137032367270681013087788114232031107270695850360227959749062877326726631689112199405650831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1139464225107245349886922745222901116621795137032367270681013087788114232031107270695850360227959749062877326726631689112199405650831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1139464225107245349886922745222901116621795137032367270681013087788114232031107270695850360227959749062877326726631689112199405650831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (17539145078684760160264875792383081640062580274472583564368947447759036497430583176947623947434118481527906528916054173605175663540 : Int) * (1139464225107245349886922745222901116621795137032367270681013087788114232031107270695850360227959749062877326726631689112199405650831 : Int) = (35078290157369520320529751584766163280125160548945167128737894895518072994861166353895247894868236963055813057832108347210351327080 : Int) * 1 * 1139464225107245349886922745222901116621795137032367270681013087788114232031107270695850360227959749062877326726631689112199405650831 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogH0)) = N3.frac (35078290157369520320529751584766163280125160548945167128737894895518072994861166353895247894868236963055813057832108347210351327080) (1139464225107245349886922745222901116621795137032367270681013087788114232031107270695850360227959749062877326726631689112199405650831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (918065342058215488197306241293132262887133275345708423694240951630435925811293124302344564430082678394584894371426429777123776333088574335761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (512601326067024490999555410169504908254614566584257272853153180560937415226709088285799639717631437490089890539008159705667567313166399238055342209433563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8593687595 : Int) * (162238806025686287149071930813035482779739787311542966103035526884016159506341034853949957011052396638763114297119140625 : Int) * (512601326067024490999555410169504908254614566584257272853153180560937415226709088285799639717631437490089890539008159705667567313166399238055342209433563 : Int) = (1394229614770551497234587367590681292659085927547145188109161899227458673729184275063852382316664258889558271478719903026123046875 : Int) * 558349501483 * 918065342058215488197306241293132262887133275345708423694240951630435925811293124302344564430082678394584894371426429777123776333088574335761 := rfl
  have hBridge31 : (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogP6) = N3.frac (1394229614770551497234587367590681292659085927547145188109161899227458673729184275063852382316664258889558271478719903026123046875) (512601326067024490999555410169504908254614566584257272853153180560937415226709088285799639717631437490089890539008159705667567313166399238055342209433563) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (558349501483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (8593687595 : Int) * (8593687595 : Int) * (311754165806314619199289 : Int) = (73851466480456884025 : Int) * 558349501483 * 558349501483 := rfl
  have hBridge36 : (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) = N3.frac (73851466480456884025) (311754165806314619199289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G022082P01LogY ^ 2) = (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogY) := pow_two q11EdgeS000G022082P01LogY
  have hBridge38 : (q11EdgeS000G022082P01LogY ^ 2) = N3.frac (73851466480456884025) (311754165806314619199289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 311754165806314619199289 - (73851466480456884025 : Int) * 1) * (311754165806314619199289 : Int) = (311680314339834162315264 : Int) * 1 * 311754165806314619199289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G022082P01LogY ^ 2)) = N3.frac (311680314339834162315264) (311754165806314619199289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (512601326067024490999555410169504908254614566584257272853153180560937415226709088285799639717631437490089890539008159705667567313166399238055342209433563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (311754165806314619199289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (512479895902484537886476304179286585696892704300008626333195488354098840592798723822745427545382500434923822795177288586356035597544014824604113869733888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (311680314339834162315264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1394229614770551497234587367590681292659085927547145188109161899227458673729184275063852382316664258889558271478719903026123046875 : Int) * 311754165806314619199289 * (512479895902484537886476304179286585696892704300008626333195488354098840592798723822745427545382500434923822795177288586356035597544014824604113869733888 : Int) = (1394229614770551497234587367590681292659085927547145188109161899227458673729184275063852382316664258889558271478719903026123046875 : Int) * 512601326067024490999555410169504908254614566584257272853153180560937415226709088285799639717631437490089890539008159705667567313166399238055342209433563 * (311680314339834162315264 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogP6) / ((1 : Rat) - (q11EdgeS000G022082P01LogY ^ 2))) = N3.frac (1394229614770551497234587367590681292659085927547145188109161899227458673729184275063852382316664258889558271478719903026123046875) (512479895902484537886476304179286585696892704300008626333195488354098840592798723822745427545382500434923822795177288586356035597544014824604113869733888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (512479895902484537886476304179286585696892704300008626333195488354098840592798723822745427545382500434923822795177288586356035597544014824604113869733888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (256239947951242268943238152089643292848446352150004313166597744177049420296399361911372713772691250217461911397588644293178017798772007412302056934866944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1394229614770551497234587367590681292659085927547145188109161899227458673729184275063852382316664258889558271478719903026123046875 : Int) * (256239947951242268943238152089643292848446352150004313166597744177049420296399361911372713772691250217461911397588644293178017798772007412302056934866944 : Int) = (1394229614770551497234587367590681292659085927547145188109161899227458673729184275063852382316664258889558271478719903026123046875 : Int) * 1 * 512479895902484537886476304179286585696892704300008626333195488354098840592798723822745427545382500434923822795177288586356035597544014824604113869733888 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogP6) / ((1 : Rat) - (q11EdgeS000G022082P01LogY ^ 2)))) = N3.frac (1394229614770551497234587367590681292659085927547145188109161899227458673729184275063852382316664258889558271478719903026123046875) (256239947951242268943238152089643292848446352150004313166597744177049420296399361911372713772691250217461911397588644293178017798772007412302056934866944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G022082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G022082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G022082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G022082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133886378157 : Int) * 274877906944 - (283471594539 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G022082P01LogUp - q11EdgeS000G022082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133886378156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (283471594539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1133886378156 : Int) = (1 : Int) * 1099511627776 * (283471594539 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G022082P01LogUp - q11EdgeS000G022082P01LogDown) / q11EdgeS000G022082P01LogDown) = N3.frac (1) (1133886378156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1139464225107245349886922745222901116621795137032367270681013087788114232031107270695850360227959749062877326726631689112199405650831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (256239947951242268943238152089643292848446352150004313166597744177049420296399361911372713772691250217461911397588644293178017798772007412302056934866944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((35078290157369520320529751584766163280125160548945167128737894895518072994861166353895247894868236963055813057832108347210351327080 : Int) * 256239947951242268943238152089643292848446352150004313166597744177049420296399361911372713772691250217461911397588644293178017798772007412302056934866944 - (1394229614770551497234587367590681292659085927547145188109161899227458673729184275063852382316664258889558271478719903026123046875 : Int) * 1139464225107245349886922745222901116621795137032367270681013087788114232031107270695850360227959749062877326726631689112199405650831) * (8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152 : Int) = (260314583398877210919323865444713985322813941166199672995416654335374467609986071561906220669740004509420156073184710474656721967670432958884516695180485 : Int) * 1139464225107245349886922745222901116621795137032367270681013087788114232031107270695850360227959749062877326726631689112199405650831 * 256239947951242268943238152089643292848446352150004313166597744177049420296399361911372713772691250217461911397588644293178017798772007412302056934866944 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogP6) / ((1 : Rat) - (q11EdgeS000G022082P01LogY ^ 2))))) = N3.frac (260314583398877210919323865444713985322813941166199672995416654335374467609986071561906220669740004509420156073184710474656721967670432958884516695180485) (8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G022082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4032096043773171842158727178076853115081181345439025084732878474160495219126309844529771592378049496257897890148365622365414899520624277403816165376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((260314583398877210919323865444713985322813941166199672995416654335374467609986071561906220669740004509420156073184710474656721967670432958884516695180485 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152) * (4032096043773171842158727178076853115081181345439025084732878474160495219126309844529771592378049496257897890148365622365414899520624277403816165376000000000000000000000 : Int) = (5713799675163318767153348171137037352948376034916083433486246193905595165008263884183803179315873124210812428476547867515454449813728965929728724991246679934271690307209 : Int) * 8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogP6) / ((1 : Rat) - (q11EdgeS000G022082P01LogY ^ 2))))) + ((q11EdgeS000G022082P01LogK : Rat) * L2.lo)) = N3.frac (5713799675163318767153348171137037352948376034916083433486246193905595165008263884183803179315873124210812428476547867515454449813728965929728724991246679934271690307209) (4032096043773171842158727178076853115081181345439025084732878474160495219126309844529771592378049496257897890148365622365414899520624277403816165376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1139464225107245349886922745222901116621795137032367270681013087788114232031107270695850360227959749062877326726631689112199405650831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (256239947951242268943238152089643292848446352150004313166597744177049420296399361911372713772691250217461911397588644293178017798772007412302056934866944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((35078290157369520320529751584766163280125160548945167128737894895518072994861166353895247894868236963055813057832108347210351327080 : Int) * 256239947951242268943238152089643292848446352150004313166597744177049420296399361911372713772691250217461911397588644293178017798772007412302056934866944 + (1394229614770551497234587367590681292659085927547145188109161899227458673729184275063852382316664258889558271478719903026123046875 : Int) * 1139464225107245349886922745222901116621795137032367270681013087788114232031107270695850360227959749062877326726631689112199405650831) * (8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152 : Int) = (260314583398877210919415884599288841721631423932460657960732154006592579192401276247255232942206130671574370330417610315743432813588028472484240816274235 : Int) * 1139464225107245349886922745222901116621795137032367270681013087788114232031107270695850360227959749062877326726631689112199405650831 * 256239947951242268943238152089643292848446352150004313166597744177049420296399361911372713772691250217461911397588644293178017798772007412302056934866944 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogP6) / ((1 : Rat) - (q11EdgeS000G022082P01LogY ^ 2))))) = N3.frac (260314583398877210919415884599288841721631423932460657960732154006592579192401276247255232942206130671574370330417610315743432813588028472484240816274235) (8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133886378156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((260314583398877210919415884599288841721631423932460657960732154006592579192401276247255232942206130671574370330417610315743432813588028472484240816274235 : Int) * 1133886378156 + (1 : Int) * 8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152) * (8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152 : Int) = (260314583406334676186916990687536324371248034257995884039765839219599407169845737358243059810482696705995560771605305197192255422310521001095222515661627 : Int) * 8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152 * 1133886378156 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogP6) / ((1 : Rat) - (q11EdgeS000G022082P01LogY ^ 2))))) + ((q11EdgeS000G022082P01LogUp - q11EdgeS000G022082P01LogDown) / q11EdgeS000G022082P01LogDown)) = N3.frac (260314583406334676186916990687536324371248034257995884039765839219599407169845737358243059810482696705995560771605305197192255422310521001095222515661627) (8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G022082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4032096043773171842158727178076853115081181345439025084732878474160495219126309844529771592378049496257897890148365622365414899520624277403816165376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((260314583406334676186916990687536324371248034257995884039765839219599407169845737358243059810482696705995560771605305197192255422310521001095222515661627 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152) * (4032096043773171842158727178076853115081181345439025084732878474160495219126309844529771592378049496257897890148365622365414899520624277403816165376000000000000000000000 : Int) = (5713799675166874763707009976198189014248409514191649853265235339244667022569783085897375729555581571706619124322828069063500571223565228902350859674474264052738990606711 : Int) * 8455918282390994875126859018958228663998729620950142334497725557842630869781178943075299554498811257176243076120425261674874587359476244605967878850609152 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogP6) / ((1 : Rat) - (q11EdgeS000G022082P01LogY ^ 2))))) + ((q11EdgeS000G022082P01LogUp - q11EdgeS000G022082P01LogDown) / q11EdgeS000G022082P01LogDown)) + ((q11EdgeS000G022082P01LogK : Rat) * L2.hi)) = N3.frac (5713799675166874763707009976198189014248409514191649853265235339244667022569783085897375729555581571706619124322828069063500571223565228902350859674474264052738990606711) (4032096043773171842158727178076853115081181345439025084732878474160495219126309844529771592378049496257897890148365622365414899520624277403816165376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4032096043773171842158727178076853115081181345439025084732878474160495219126309844529771592378049496257897890148365622365414899520624277403816165376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558095123087 : Int) * 4032096043773171842158727178076853115081181345439025084732878474160495219126309844529771592378049496257897890148365622365414899520624277403816165376000000000000000000000 ≤ (5713799675163318767153348171137037352948376034916083433486246193905595165008263884183803179315873124210812428476547867515454449813728965929728724991246679934271690307209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3434735002442811138449938414350542627145452064934688456115923314828765977971472001726651966793249567065382581778426990664814525297894650191620770374742898714329097437184 rfl
  have hInt114 : (5713799675163318767153348171137037352948376034916083433486246193905595165008263884183803179315873124210812428476547867515454449813728965929728724991246679934271690307209 : Int) * 1099511627776 < ((1558095123087 : Int)+1) * 4032096043773171842158727178076853115081181345439025084732878474160495219126309844529771592378049496257897890148365622365414899520624277403816165376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597361041330360703708788763726310487935729280504336628616955159331729241154837842803119625584799929192515308369938631700600374222729627212195395001257101285670902562815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogP6) / ((1 : Rat) - (q11EdgeS000G022082P01LogY ^ 2))))) + ((q11EdgeS000G022082P01LogK : Rat) * L2.lo))) = N3.frac (1558095123087) 1099511627776 := root129_rdn_cert (1558095123087 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4032096043773171842158727178076853115081181345439025084732878474160495219126309844529771592378049496257897890148365622365414899520624277403816165376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558095123089 : Int)-1) * 4032096043773171842158727178076853115081181345439025084732878474160495219126309844529771592378049496257897890148365622365414899520624277403816165376000000000000000000000 < (5713799675166874763707009976198189014248409514191649853265235339244667022569783085897375729555581571706619124322828069063500571223565228902350859674474264052738990606711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3312498517752176712476469573480124633639066195096540726980986401166262294415405383530254472187451154991166970323607391951793144437830201311271744558690273247985439604735 rfl
  have hInt118 : (5713799675166874763707009976198189014248409514191649853265235339244667022569783085897375729555581571706619124322828069063500571223565228902350859674474264052738990606711 : Int) * 1099511627776 ≤ (1558095123089 : Int) * 4032096043773171842158727178076853115081181345439025084732878474160495219126309844529771592378049496257897890148365622365414899520624277403816165376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 719597526020995129682257604596728481442115150342484357751892072994232924710904460999517120190598341266730919824758230413621755082794076092544420817309726752014560395264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogP6) / ((1 : Rat) - (q11EdgeS000G022082P01LogY ^ 2))))) + ((q11EdgeS000G022082P01LogUp - q11EdgeS000G022082P01LogDown) / q11EdgeS000G022082P01LogDown)) + ((q11EdgeS000G022082P01LogK : Rat) * L2.hi))) = N3.frac (1558095123089) 1099511627776 := root129_rup_cert (1558095123089 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G022082P01LogPositive.lo = N3.frac (1558095123087) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G022082P01LogPositive.hi = N3.frac (1558095123089) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558095123087 : Int) * 1099511627776 = (1558095123087 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogP6) / ((1 : Rat) - (q11EdgeS000G022082P01LogY ^ 2))))) + ((q11EdgeS000G022082P01LogK : Rat) * L2.lo))) = q11EdgeS000G022082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558095123089 : Int) * 1099511627776 = (1558095123089 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G022082P01LogY * q11EdgeS000G022082P01LogP6) / ((1 : Rat) - (q11EdgeS000G022082P01LogY ^ 2))))) + ((q11EdgeS000G022082P01LogUp - q11EdgeS000G022082P01LogDown) / q11EdgeS000G022082P01LogDown)) + ((q11EdgeS000G022082P01LogK : Rat) * L2.hi))) = q11EdgeS000G022082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G022082P01LogValue : QI := ⟨((1558095123087 : Rat) / 1099511627776), ((1558095123089 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082P01LogValue_exact : logI q11EdgeS000G022082P01LogArgument = q11EdgeS000G022082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G022082P01LogArgument q11EdgeS000G022082P01LogK q11EdgeS000G022082P01LogPositive q11EdgeS000G022082P01LogValue q11EdgeS000G022082P01LogK_exact q11EdgeS000G022082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P01LogArgument = N3.frac (25796952899943951109145097879404996600773489) (6253723966770016940941164978187675506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6253723966770016940941164978187675506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6253723966770016940941164978187675506249999 rfl
  have hInt7 : (0 : Int) * 6253723966770016940941164978187675506250000 < (25796952899943951109145097879404996600773489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25796952899943951109145097879404996600773488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G022082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P01LogPositive.lo = N3.frac (1558095123087) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G022082P01LogPositive.hi = N3.frac (1558095123089) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G022082P01LogValue.lo = N3.frac (1558095123087) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G022082P01LogValue.hi = N3.frac (1558095123089) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1558095123087 : Int) * 1099511627776 = (1558095123087 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G022082P01LogPositive.lo = q11EdgeS000G022082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1558095123089 : Int) * 1099511627776 = (1558095123089 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G022082P01LogPositive.hi = q11EdgeS000G022082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G022082P01AtanMagnitude : Rat := ((725444127540087627169 : Rat) / 14115393975000000000)
def q11EdgeS000G022082P01AtanReduced : Rat := ((14115393975000000000 : Rat) / 725444127540087627169)
def q11EdgeS000G022082P01AtanRatio : Rat := ((14115393975000000000 : Rat) / 725444127540087627169)
def q11EdgeS000G022082P01AtanDown : Rat := ((10696922903 : Rat) / 549755813888)
def q11EdgeS000G022082P01AtanUp : Rat := ((21393845807 : Rat) / 1099511627776)
def q11EdgeS000G022082P01AtanIndex : Nat := 0
theorem q11EdgeS000G022082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G022082P01AtanArgument = q11EdgeS000G022082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G022082P01AtanArgument = N3.frac (725444127540087627169) (14115393975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14115393975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14115393974999999999 rfl
  have hInt5 : (0 : Int) * 14115393975000000000 ≤ (725444127540087627169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 725444127540087627169 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G022082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G022082P01AtanMagnitude = N3.frac (725444127540087627169) (14115393975000000000) := rfl
  have hInt8 : (14115393975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14115393975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (725444127540087627169 : Int) * 14115393975000000000 = (725444127540087627169 : Int) * 14115393975000000000 := rfl
  have hBridge11 : q11EdgeS000G022082P01AtanArgument = q11EdgeS000G022082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G022082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G022082P01AtanMagnitude = q11EdgeS000G022082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G022082P01AtanMagnitude = N3.frac (725444127540087627169) (14115393975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14115393975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14115393974999999999 rfl
  have hInt5 : (1 : Int) * 14115393975000000000 < (725444127540087627169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 711328733565087627168 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G022082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14115393975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (725444127540087627169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (725444127540087627169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14115393975000000000 * (725444127540087627169 : Int) = (14115393975000000000 : Int) * 1 * (725444127540087627169 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G022082P01AtanMagnitude) = N3.frac (14115393975000000000) (725444127540087627169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G022082P01AtanReduced = N3.frac (14115393975000000000) (725444127540087627169) := rfl
  have hInt14 : (725444127540087627169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (725444127540087627169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14115393975000000000 : Int) * 725444127540087627169 = (14115393975000000000 : Int) * 725444127540087627169 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G022082P01AtanMagnitude) = q11EdgeS000G022082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G022082P01AtanIndex_exact : atIdx q11EdgeS000G022082P01AtanReduced = q11EdgeS000G022082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G022082P01AtanReduced = N3.frac (14115393975000000000) (725444127540087627169) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (725444127540087627169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 725444127540087627168 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14115393975000000000 : Int) * 8 < (1 : Int) * 725444127540087627169 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 612520975740087627168 rfl
  have hBridge13 : q11EdgeS000G022082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G022082P01AtanIndex]
theorem q11EdgeS000G022082P01AtanRatio_exact : (q11EdgeS000G022082P01AtanReduced - (q11EdgeS000G022082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G022082P01AtanReduced * ((q11EdgeS000G022082P01AtanIndex : Rat) / 4)) = q11EdgeS000G022082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G022082P01AtanReduced = N3.frac (14115393975000000000) (725444127540087627169) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G022082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G022082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G022082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G022082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (725444127540087627169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (725444127540087627169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14115393975000000000 : Int) * 1 - (0 : Int) * 725444127540087627169) * (725444127540087627169 : Int) = (14115393975000000000 : Int) * 725444127540087627169 * 1 := rfl
  have hBridge16 : (q11EdgeS000G022082P01AtanReduced - ((q11EdgeS000G022082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (14115393975000000000) (725444127540087627169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (725444127540087627169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14115393975000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 725444127540087627169 * 1 := rfl
  have hBridge22 : (q11EdgeS000G022082P01AtanReduced * ((q11EdgeS000G022082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G022082P01AtanReduced * ((q11EdgeS000G022082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (725444127540087627169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (725444127540087627169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14115393975000000000 : Int) * 1 * (725444127540087627169 : Int) = (14115393975000000000 : Int) * 725444127540087627169 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P01AtanReduced - ((q11EdgeS000G022082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P01AtanReduced * ((q11EdgeS000G022082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14115393975000000000) (725444127540087627169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G022082P01AtanRatio = N3.frac (14115393975000000000) (725444127540087627169) := rfl
  have hInt35 : (725444127540087627169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (725444127540087627169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14115393975000000000 : Int) * 725444127540087627169 = (14115393975000000000 : Int) * 725444127540087627169 := rfl
  have hBridge38 : ((q11EdgeS000G022082P01AtanReduced - ((q11EdgeS000G022082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P01AtanReduced * ((q11EdgeS000G022082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G022082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G022082P01AtanDown_exact : rdn q11EdgeS000G022082P01AtanRatio = q11EdgeS000G022082P01AtanDown := by
  have hBridge1 : q11EdgeS000G022082P01AtanRatio = N3.frac (14115393975000000000) (725444127540087627169) := rfl
  have hInt2 : 0 < (725444127540087627169 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21393845806 : Int) * 725444127540087627169 ≤ (14115393975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 690960270217997696786 rfl
  have hInt4 : (14115393975000000000 : Int) * 1099511627776 < ((21393845806 : Int)+1) * 725444127540087627169 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34483857322089930382 rfl
  have hBridge5 : (rdn q11EdgeS000G022082P01AtanRatio) = N3.frac (21393845806) 1099511627776 := root129_rdn_cert (21393845806 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P01AtanDown = N3.frac (10696922903) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21393845806 : Int) * 549755813888 = (10696922903 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G022082P01AtanRatio) = q11EdgeS000G022082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G022082P01AtanUp_exact : rup q11EdgeS000G022082P01AtanRatio = q11EdgeS000G022082P01AtanUp := by
  have hBridge1 : q11EdgeS000G022082P01AtanRatio = N3.frac (14115393975000000000) (725444127540087627169) := rfl
  have hInt2 : 0 < (725444127540087627169 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21393845807 : Int)-1) * 725444127540087627169 < (14115393975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 690960270217997696785 rfl
  have hInt4 : (14115393975000000000 : Int) * 1099511627776 ≤ (21393845807 : Int) * 725444127540087627169 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34483857322089930383 rfl
  have hBridge5 : (rup q11EdgeS000G022082P01AtanRatio) = N3.frac (21393845807) 1099511627776 := root129_rup_cert (21393845807 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P01AtanUp = N3.frac (21393845807) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21393845807 : Int) * 1099511627776 = (21393845807 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G022082P01AtanRatio) = q11EdgeS000G022082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G022082P01AtanH0 : Rat := ((8736686442024108635990635422268589667304768673840176233571079476510962787766842474826022060904361092516945222831248241237 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G022082P01AtanH1 : Rat := ((9634784229616120786030884876143997691669694716634016467828001359033037825404978121894039811236347 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G022082P01AtanH2 : Rat := ((19126468684257452163702546599116135878691448643913179111525413427749715637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G022082P01AtanH3 : Rat := ((9040379347159227098515274457137000856094545510175 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G022082P01AtanH4 : Rat := ((3323516186503895696915303 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G022082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P01AtanP1 : Rat := ((114424159592725947409 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G022082P01AtanP2 : Rat := ((13092888298501617450830156793896633813281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G022082P01AtanP3 : Rat := ((1498142740197483158000545741641950816226041681471925131738929 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G022082P01AtanP4 : Rat := ((171423723997040579308345120611606214119794214107932320858561383730784827171984961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G022082P01AtanP5 : Rat := ((19615015552616775990754997790493670244288044987752829620399822946214304719726163207709911191824916049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G022082P01AtanP6 : Rat := ((2244431670006423518900580635451477103098046490841046765242748723041516940495128350286859202423669258566103491795414067041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G022082P01AtanH6_exact : hsum (-q11EdgeS000G022082P01AtanDown ^ 2) 6 0 = q11EdgeS000G022082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G022082P01AtanDown = N3.frac (10696922903) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10696922903 : Int) * (10696922903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114424159592725947409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P01AtanDown ^ 2) = (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) := pow_two q11EdgeS000G022082P01AtanDown
  have hBridge8 : (q11EdgeS000G022082P01AtanDown ^ 2) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P01AtanDown ^ 2)) = N3.frac (-114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G022082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G022082P01AtanH5_exact : hsum (-q11EdgeS000G022082P01AtanDown ^ 2) 5 1 = q11EdgeS000G022082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G022082P01AtanDown = N3.frac (10696922903) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10696922903 : Int) * (10696922903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114424159592725947409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P01AtanDown ^ 2) = (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) := pow_two q11EdgeS000G022082P01AtanDown
  have hBridge8 : (q11EdgeS000G022082P01AtanDown ^ 2) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P01AtanDown ^ 2)) = N3.frac (-114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-114424159592725947409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH6)) = q11EdgeS000G022082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P01AtanDown ^ 2) 5 0 q11EdgeS000G022082P01AtanH6 q11EdgeS000G022082P01AtanH5 q11EdgeS000G022082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5c9ec39edfc4e185 : q11EdgeS000G022082P01AtanH4 = N3.frac (3323516186503895696915303) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G022082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P01AtanH4_exact : hsum (-q11EdgeS000G022082P01AtanDown ^ 2) 4 2 = q11EdgeS000G022082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G022082P01AtanDown = N3.frac (10696922903) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10696922903 : Int) * (10696922903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114424159592725947409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P01AtanDown ^ 2) = (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) := pow_two q11EdgeS000G022082P01AtanDown
  have hBridge8 : (q11EdgeS000G022082P01AtanDown ^ 2) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P01AtanDown ^ 2)) = N3.frac (-114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P01AtanH4 = N3.frac (3323516186503895696915303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5c9ec39edfc4e185
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-114424159592725947409 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-114424159592725947409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH5) = N3.frac (-114424159592725947409) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-114424159592725947409 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323516186503895696915303 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH5)) = N3.frac (3323516186503895696915303) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323516186503895696915303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323516186503895696915303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH5)) = q11EdgeS000G022082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P01AtanDown ^ 2) 4 1 q11EdgeS000G022082P01AtanH5 q11EdgeS000G022082P01AtanH4 q11EdgeS000G022082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ceb25a85665db79b : q11EdgeS000G022082P01AtanH3 = N3.frac (9040379347159227098515274457137000856094545510175) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G022082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P01AtanH3_exact : hsum (-q11EdgeS000G022082P01AtanDown ^ 2) 3 3 = q11EdgeS000G022082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G022082P01AtanDown = N3.frac (10696922903) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10696922903 : Int) * (10696922903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114424159592725947409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P01AtanDown ^ 2) = (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) := pow_two q11EdgeS000G022082P01AtanDown
  have hBridge8 : (q11EdgeS000G022082P01AtanDown ^ 2) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P01AtanDown ^ 2)) = N3.frac (-114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P01AtanH3 = N3.frac (9040379347159227098515274457137000856094545510175) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ceb25a85665db79b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P01AtanH4 = N3.frac (3323516186503895696915303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5c9ec39edfc4e185
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-114424159592725947409 : Int) * (3323516186503895696915303 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-380290546533529695717920756428618289505299927 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH4) = N3.frac (-380290546533529695717920756428618289505299927) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-380290546533529695717920756428618289505299927 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040379347159227098515274457137000856094545510175 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH4)) = N3.frac (9040379347159227098515274457137000856094545510175) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040379347159227098515274457137000856094545510175 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040379347159227098515274457137000856094545510175 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH4)) = q11EdgeS000G022082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P01AtanDown ^ 2) 3 2 q11EdgeS000G022082P01AtanH4 q11EdgeS000G022082P01AtanH3 q11EdgeS000G022082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8183be5c9df42212 : q11EdgeS000G022082P01AtanH2 = N3.frac (19126468684257452163702546599116135878691448643913179111525413427749715637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G022082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P01AtanH2_exact : hsum (-q11EdgeS000G022082P01AtanDown ^ 2) 2 4 = q11EdgeS000G022082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G022082P01AtanDown = N3.frac (10696922903) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10696922903 : Int) * (10696922903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114424159592725947409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P01AtanDown ^ 2) = (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) := pow_two q11EdgeS000G022082P01AtanDown
  have hBridge8 : (q11EdgeS000G022082P01AtanDown ^ 2) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P01AtanDown ^ 2)) = N3.frac (-114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P01AtanH2 = N3.frac (19126468684257452163702546599116135878691448643913179111525413427749715637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8183be5c9df42212
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P01AtanH3 = N3.frac (9040379347159227098515274457137000856094545510175) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ceb25a85665db79b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-114424159592725947409 : Int) * (9040379347159227098515274457137000856094545510175 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1034437809198131013319330223155735100605085388626483877020744124386575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH3) = N3.frac (-1034437809198131013319330223155735100605085388626483877020744124386575) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1034437809198131013319330223155735100605085388626483877020744124386575 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19126468684257452163702546599116135878691448643913179111525413427749715637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH3)) = N3.frac (19126468684257452163702546599116135878691448643913179111525413427749715637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19126468684257452163702546599116135878691448643913179111525413427749715637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19126468684257452163702546599116135878691448643913179111525413427749715637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH3)) = q11EdgeS000G022082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P01AtanDown ^ 2) 2 3 q11EdgeS000G022082P01AtanH3 q11EdgeS000G022082P01AtanH2 q11EdgeS000G022082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7ceeff1c05b51b4b : q11EdgeS000G022082P01AtanH1 = N3.frac (9634784229616120786030884876143997691669694716634016467828001359033037825404978121894039811236347) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G022082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P01AtanH1_exact : hsum (-q11EdgeS000G022082P01AtanDown ^ 2) 1 5 = q11EdgeS000G022082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G022082P01AtanDown = N3.frac (10696922903) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10696922903 : Int) * (10696922903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114424159592725947409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P01AtanDown ^ 2) = (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) := pow_two q11EdgeS000G022082P01AtanDown
  have hBridge8 : (q11EdgeS000G022082P01AtanDown ^ 2) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P01AtanDown ^ 2)) = N3.frac (-114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P01AtanH1 = N3.frac (9634784229616120786030884876143997691669694716634016467828001359033037825404978121894039811236347) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7ceeff1c05b51b4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P01AtanH2 = N3.frac (19126468684257452163702546599116135878691448643913179111525413427749715637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8183be5c9df42212
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-114424159592725947409 : Int) * (19126468684257452163702546599116135878691448643913179111525413427749715637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-2188530105172749774779462238161262885476077592288021581502770008617578019396234654871166934533 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH2) = N3.frac (-2188530105172749774779462238161262885476077592288021581502770008617578019396234654871166934533) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-2188530105172749774779462238161262885476077592288021581502770008617578019396234654871166934533 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9634784229616120786030884876143997691669694716634016467828001359033037825404978121894039811236347 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH2)) = N3.frac (9634784229616120786030884876143997691669694716634016467828001359033037825404978121894039811236347) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9634784229616120786030884876143997691669694716634016467828001359033037825404978121894039811236347 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9634784229616120786030884876143997691669694716634016467828001359033037825404978121894039811236347 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH2)) = q11EdgeS000G022082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P01AtanDown ^ 2) 1 4 q11EdgeS000G022082P01AtanH2 q11EdgeS000G022082P01AtanH1 q11EdgeS000G022082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2b88fde70ea436ca : q11EdgeS000G022082P01AtanH0 = N3.frac (8736686442024108635990635422268589667304768673840176233571079476510962787766842474826022060904361092516945222831248241237) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G022082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P01AtanH0_exact : hsum (-q11EdgeS000G022082P01AtanDown ^ 2) 0 6 = q11EdgeS000G022082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G022082P01AtanDown = N3.frac (10696922903) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10696922903 : Int) * (10696922903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114424159592725947409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P01AtanDown ^ 2) = (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) := pow_two q11EdgeS000G022082P01AtanDown
  have hBridge8 : (q11EdgeS000G022082P01AtanDown ^ 2) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P01AtanDown ^ 2)) = N3.frac (-114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P01AtanH0 = N3.frac (8736686442024108635990635422268589667304768673840176233571079476510962787766842474826022060904361092516945222831248241237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2b88fde70ea436ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P01AtanH1 = N3.frac (9634784229616120786030884876143997691669694716634016467828001359033037825404978121894039811236347) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7ceeff1c05b51b4b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-114424159592725947409 : Int) * (9634784229616120786030884876143997691669694716634016467828001359033037825404978121894039811236347 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1102452088331074124364510339258130109714306778241219513134068814568472280378950361205623778917799988332600299191274923 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH1) = N3.frac (-1102452088331074124364510339258130109714306778241219513134068814568472280378950361205623778917799988332600299191274923) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1102452088331074124364510339258130109714306778241219513134068814568472280378950361205623778917799988332600299191274923 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736686442024108635990635422268589667304768673840176233571079476510962787766842474826022060904361092516945222831248241237 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH1)) = N3.frac (8736686442024108635990635422268589667304768673840176233571079476510962787766842474826022060904361092516945222831248241237) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736686442024108635990635422268589667304768673840176233571079476510962787766842474826022060904361092516945222831248241237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736686442024108635990635422268589667304768673840176233571079476510962787766842474826022060904361092516945222831248241237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P01AtanDown ^ 2)) * q11EdgeS000G022082P01AtanH1)) = q11EdgeS000G022082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P01AtanDown ^ 2) 0 5 q11EdgeS000G022082P01AtanH1 q11EdgeS000G022082P01AtanH0 q11EdgeS000G022082P01AtanH1_exact hBridge33
theorem q11EdgeS000G022082P01AtanP0_exact : (q11EdgeS000G022082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G022082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_518c42e0a4989d13 : q11EdgeS000G022082P01AtanP1 = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G022082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P01AtanP1_exact : (q11EdgeS000G022082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G022082P01AtanP1 = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_518c42e0a4989d13
  have hBridge2 : q11EdgeS000G022082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P01AtanDown = N3.frac (10696922903) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10696922903 : Int) * (10696922903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114424159592725947409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P01AtanDown ^ 2) = (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) := pow_two q11EdgeS000G022082P01AtanDown
  have hBridge10 : (q11EdgeS000G022082P01AtanDown ^ 2) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (114424159592725947409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114424159592725947409 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P01AtanP0 * (q11EdgeS000G022082P01AtanDown ^ 2)) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114424159592725947409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (114424159592725947409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P01AtanP0 * (q11EdgeS000G022082P01AtanDown ^ 2)) = q11EdgeS000G022082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P01AtanDown ^ 2) 0 q11EdgeS000G022082P01AtanP0 q11EdgeS000G022082P01AtanP1 q11EdgeS000G022082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a2b021b6fc6073f0 : q11EdgeS000G022082P01AtanP2 = N3.frac (13092888298501617450830156793896633813281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G022082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P01AtanP2_exact : (q11EdgeS000G022082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G022082P01AtanP2 = N3.frac (13092888298501617450830156793896633813281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a2b021b6fc6073f0
  have hBridge2 : q11EdgeS000G022082P01AtanP1 = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_518c42e0a4989d13
  have hBridge3 : q11EdgeS000G022082P01AtanDown = N3.frac (10696922903) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10696922903 : Int) * (10696922903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114424159592725947409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P01AtanDown ^ 2) = (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) := pow_two q11EdgeS000G022082P01AtanDown
  have hBridge10 : (q11EdgeS000G022082P01AtanDown ^ 2) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114424159592725947409 : Int) * (114424159592725947409 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (13092888298501617450830156793896633813281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P01AtanP1 * (q11EdgeS000G022082P01AtanDown ^ 2)) = N3.frac (13092888298501617450830156793896633813281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13092888298501617450830156793896633813281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (13092888298501617450830156793896633813281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P01AtanP1 * (q11EdgeS000G022082P01AtanDown ^ 2)) = q11EdgeS000G022082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P01AtanDown ^ 2) 1 q11EdgeS000G022082P01AtanP1 q11EdgeS000G022082P01AtanP2 q11EdgeS000G022082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b966d4f0fe066750 : q11EdgeS000G022082P01AtanP3 = N3.frac (1498142740197483158000545741641950816226041681471925131738929) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G022082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P01AtanP3_exact : (q11EdgeS000G022082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G022082P01AtanP3 = N3.frac (1498142740197483158000545741641950816226041681471925131738929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b966d4f0fe066750
  have hBridge2 : q11EdgeS000G022082P01AtanP2 = N3.frac (13092888298501617450830156793896633813281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a2b021b6fc6073f0
  have hBridge3 : q11EdgeS000G022082P01AtanDown = N3.frac (10696922903) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10696922903 : Int) * (10696922903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114424159592725947409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P01AtanDown ^ 2) = (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) := pow_two q11EdgeS000G022082P01AtanDown
  have hBridge10 : (q11EdgeS000G022082P01AtanDown ^ 2) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13092888298501617450830156793896633813281 : Int) * (114424159592725947409 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1498142740197483158000545741641950816226041681471925131738929 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P01AtanP2 * (q11EdgeS000G022082P01AtanDown ^ 2)) = N3.frac (1498142740197483158000545741641950816226041681471925131738929) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1498142740197483158000545741641950816226041681471925131738929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1498142740197483158000545741641950816226041681471925131738929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P01AtanP2 * (q11EdgeS000G022082P01AtanDown ^ 2)) = q11EdgeS000G022082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P01AtanDown ^ 2) 2 q11EdgeS000G022082P01AtanP2 q11EdgeS000G022082P01AtanP3 q11EdgeS000G022082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd0c8d8a7cd0f5c7 : q11EdgeS000G022082P01AtanP4 = N3.frac (171423723997040579308345120611606214119794214107932320858561383730784827171984961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G022082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P01AtanP4_exact : (q11EdgeS000G022082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G022082P01AtanP4 = N3.frac (171423723997040579308345120611606214119794214107932320858561383730784827171984961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cd0c8d8a7cd0f5c7
  have hBridge2 : q11EdgeS000G022082P01AtanP3 = N3.frac (1498142740197483158000545741641950816226041681471925131738929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b966d4f0fe066750
  have hBridge3 : q11EdgeS000G022082P01AtanDown = N3.frac (10696922903) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10696922903 : Int) * (10696922903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114424159592725947409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P01AtanDown ^ 2) = (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) := pow_two q11EdgeS000G022082P01AtanDown
  have hBridge10 : (q11EdgeS000G022082P01AtanDown ^ 2) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1498142740197483158000545741641950816226041681471925131738929 : Int) * (114424159592725947409 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (171423723997040579308345120611606214119794214107932320858561383730784827171984961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P01AtanP3 * (q11EdgeS000G022082P01AtanDown ^ 2)) = N3.frac (171423723997040579308345120611606214119794214107932320858561383730784827171984961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (171423723997040579308345120611606214119794214107932320858561383730784827171984961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (171423723997040579308345120611606214119794214107932320858561383730784827171984961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P01AtanP3 * (q11EdgeS000G022082P01AtanDown ^ 2)) = q11EdgeS000G022082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P01AtanDown ^ 2) 3 q11EdgeS000G022082P01AtanP3 q11EdgeS000G022082P01AtanP4 q11EdgeS000G022082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_be4045ad713eef6a : q11EdgeS000G022082P01AtanP5 = N3.frac (19615015552616775990754997790493670244288044987752829620399822946214304719726163207709911191824916049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G022082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P01AtanP5_exact : (q11EdgeS000G022082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G022082P01AtanP5 = N3.frac (19615015552616775990754997790493670244288044987752829620399822946214304719726163207709911191824916049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_be4045ad713eef6a
  have hBridge2 : q11EdgeS000G022082P01AtanP4 = N3.frac (171423723997040579308345120611606214119794214107932320858561383730784827171984961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cd0c8d8a7cd0f5c7
  have hBridge3 : q11EdgeS000G022082P01AtanDown = N3.frac (10696922903) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10696922903 : Int) * (10696922903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114424159592725947409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P01AtanDown ^ 2) = (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) := pow_two q11EdgeS000G022082P01AtanDown
  have hBridge10 : (q11EdgeS000G022082P01AtanDown ^ 2) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (171423723997040579308345120611606214119794214107932320858561383730784827171984961 : Int) * (114424159592725947409 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (19615015552616775990754997790493670244288044987752829620399822946214304719726163207709911191824916049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P01AtanP4 * (q11EdgeS000G022082P01AtanDown ^ 2)) = N3.frac (19615015552616775990754997790493670244288044987752829620399822946214304719726163207709911191824916049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19615015552616775990754997790493670244288044987752829620399822946214304719726163207709911191824916049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (19615015552616775990754997790493670244288044987752829620399822946214304719726163207709911191824916049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P01AtanP4 * (q11EdgeS000G022082P01AtanDown ^ 2)) = q11EdgeS000G022082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P01AtanDown ^ 2) 4 q11EdgeS000G022082P01AtanP4 q11EdgeS000G022082P01AtanP5 q11EdgeS000G022082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b38f91428e88885f : q11EdgeS000G022082P01AtanP6 = N3.frac (2244431670006423518900580635451477103098046490841046765242748723041516940495128350286859202423669258566103491795414067041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G022082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P01AtanP6_exact : (q11EdgeS000G022082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G022082P01AtanP6 = N3.frac (2244431670006423518900580635451477103098046490841046765242748723041516940495128350286859202423669258566103491795414067041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b38f91428e88885f
  have hBridge2 : q11EdgeS000G022082P01AtanP5 = N3.frac (19615015552616775990754997790493670244288044987752829620399822946214304719726163207709911191824916049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_be4045ad713eef6a
  have hBridge3 : q11EdgeS000G022082P01AtanDown = N3.frac (10696922903) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10696922903 : Int) * (10696922903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114424159592725947409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P01AtanDown ^ 2) = (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanDown) := pow_two q11EdgeS000G022082P01AtanDown
  have hBridge10 : (q11EdgeS000G022082P01AtanDown ^ 2) = N3.frac (114424159592725947409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19615015552616775990754997790493670244288044987752829620399822946214304719726163207709911191824916049 : Int) * (114424159592725947409 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2244431670006423518900580635451477103098046490841046765242748723041516940495128350286859202423669258566103491795414067041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P01AtanP5 * (q11EdgeS000G022082P01AtanDown ^ 2)) = N3.frac (2244431670006423518900580635451477103098046490841046765242748723041516940495128350286859202423669258566103491795414067041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2244431670006423518900580635451477103098046490841046765242748723041516940495128350286859202423669258566103491795414067041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2244431670006423518900580635451477103098046490841046765242748723041516940495128350286859202423669258566103491795414067041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P01AtanP5 * (q11EdgeS000G022082P01AtanDown ^ 2)) = q11EdgeS000G022082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P01AtanDown ^ 2) 5 q11EdgeS000G022082P01AtanP5 q11EdgeS000G022082P01AtanP6 q11EdgeS000G022082P01AtanP5_exact hBridge19
def q11EdgeS000G022082P01AtanSeries : QI := ⟨((367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097 : Rat) / (45045 * 2 ^ 507)), ((367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G022082P01AtanShifted : QI := ⟨((367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097 : Rat) / (45045 * 2 ^ 507)), ((367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G022082P01AtanPositive : QI := ⟨((558459649775165354716346589021673756902853830388510864138952048040557743145340684884710682661382120618548961137862763356210406225607959017971025127331328377850736565726221 : Rat) / (859165191650390625 * 2 ^ 507)), ((558459649775492759221508643865095380857153652911697268562726480310937806699413150166455180109345758175778699546764512708408467086687557057428750852986360764044122595087347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G022082P01AtanValue : QI := ⟨((852858839823 : Rat) / 549755813888), ((53303677489 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_d2bc9a761f2eac3c : q11EdgeS000G022082P01AtanSeries.lo = N3.frac (367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91b62884f245651d : q11EdgeS000G022082P01AtanSeries.hi = N3.frac (367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P01AtanSeries_exact : atser q11EdgeS000G022082P01AtanRatio = q11EdgeS000G022082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G022082P01AtanRatio q11EdgeS000G022082P01AtanDown q11EdgeS000G022082P01AtanUp q11EdgeS000G022082P01AtanH0 q11EdgeS000G022082P01AtanP6 q11EdgeS000G022082P01AtanSeries
    q11EdgeS000G022082P01AtanDown_exact q11EdgeS000G022082P01AtanUp_exact q11EdgeS000G022082P01AtanH0_exact q11EdgeS000G022082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P01AtanDown = N3.frac (10696922903) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G022082P01AtanUp = N3.frac (21393845807) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082P01AtanH0 = N3.frac (8736686442024108635990635422268589667304768673840176233571079476510962787766842474826022060904361092516945222831248241237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2b88fde70ea436ca
  have hBridge7 : q11EdgeS000G022082P01AtanP6 = N3.frac (2244431670006423518900580635451477103098046490841046765242748723041516940495128350286859202423669258566103491795414067041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b38f91428e88885f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10696922903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10696922903 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G022082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10696922903 : Int) * (8736686442024108635990635422268589667304768673840176233571079476510962787766842474826022060904361092516945222831248241237 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (93455661298017269346488318141987953029701530308317918114442757530723368375043865492959676323671121063126613269700017815766534351011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanH0) = N3.frac (93455661298017269346488318141987953029701530308317918114442757530723368375043865492959676323671121063126613269700017815766534351011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10696922903 : Int) * (2244431670006423518900580635451477103098046490841046765242748723041516940495128350286859202423669258566103491795414067041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (24008512535110249896445474379359199169309585762436372875619223170176806380644826610108110822342060801252781380854637324099250340023 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanP6) = N3.frac (24008512535110249896445474379359199169309585762436372875619223170176806380644826610108110822342060801252781380854637324099250340023) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (24008512535110249896445474379359199169309585762436372875619223170176806380644826610108110822342060801252781380854637324099250340023 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (24008512535110249896445474379359199169309585762436372875619223170176806380644826610108110822342060801252781380854637324099250340023 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanP6) / (13 : Rat)) = N3.frac (24008512535110249896445474379359199169309585762436372875619223170176806380644826610108110822342060801252781380854637324099250340023) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((93455661298017269346488318141987953029701530308317918114442757530723368375043865492959676323671121063126613269700017815766534351011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (24008512535110249896445474379359199169309585762436372875619223170176806380644826610108110822342060801252781380854637324099250340023 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanH0) - ((q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanP6) / (13 : Rat))) = N3.frac (367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((93455661298017269346488318141987953029701530308317918114442757530723368375043865492959676323671121063126613269700017815766534351011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (24008512535110249896445474379359199169309585762436372875619223170176806380644826610108110822342060801252781380854637324099250340023 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (367188126280081295787301758342181929760155174325424689764553732861153867741309899301109413396997874112906920525488533205511720408278417080338865661942197487 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanH0) + ((q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanP6) / (13 : Rat))) = N3.frac (367188126280081295787301758342181929760155174325424689764553732861153867741309899301109413396997874112906920525488533205511720408278417080338865661942197487) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21393845807 : Int) * 549755813888 - (10696922903 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G022082P01AtanUp - q11EdgeS000G022082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((367188126280081295787301758342181929760155174325424689764553732861153867741309899301109413396997874112906920525488533205511720408278417080338865661942197487 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanH0) + ((q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P01AtanUp - q11EdgeS000G022082P01AtanDown)) = N3.frac (367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G022082P01AtanSeries.lo = N3.frac (367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2bc9a761f2eac3c
  have hBridge52 : q11EdgeS000G022082P01AtanSeries.hi = N3.frac (367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_91b62884f245651d
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanH0) - ((q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanP6) / (13 : Rat))) = q11EdgeS000G022082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanH0) + ((q11EdgeS000G022082P01AtanDown * q11EdgeS000G022082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P01AtanUp - q11EdgeS000G022082P01AtanDown)) = q11EdgeS000G022082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_56b5db3e40d75c0a : q11EdgeS000G022082P01AtanShifted.lo = N3.frac (367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f44ab9ebae33a23 : q11EdgeS000G022082P01AtanShifted.hi = N3.frac (367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P01AtanShifted_exact : atanS q11EdgeS000G022082P01AtanReduced = q11EdgeS000G022082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G022082P01AtanReduced q11EdgeS000G022082P01AtanRatio q11EdgeS000G022082P01AtanIndex q11EdgeS000G022082P01AtanSeries q11EdgeS000G022082P01AtanShifted
    q11EdgeS000G022082P01AtanIndex_exact q11EdgeS000G022082P01AtanRatio_exact q11EdgeS000G022082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P01AtanSeries.lo = N3.frac (367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2bc9a761f2eac3c
  have hBridge5 : q11EdgeS000G022082P01AtanSeries.hi = N3.frac (367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_91b62884f245651d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G022082P01AtanSeries.lo) = N3.frac (367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G022082P01AtanSeries.hi) = N3.frac (367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G022082P01AtanShifted.lo = N3.frac (367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56b5db3e40d75c0a
  have hBridge17 : q11EdgeS000G022082P01AtanShifted.hi = N3.frac (367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f44ab9ebae33a23
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G022082P01AtanSeries.lo) = q11EdgeS000G022082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G022082P01AtanSeries.hi) = q11EdgeS000G022082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G022082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6cbf2f2b90f3d7cb : q11EdgeS000G022082P01AtanPositive.lo = N3.frac (558459649775165354716346589021673756902853830388510864138952048040557743145340684884710682661382120618548961137862763356210406225607959017971025127331328377850736565726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e19018d088f0740a : q11EdgeS000G022082P01AtanPositive.hi = N3.frac (558459649775492759221508643865095380857153652911697268562726480310937806699413150166455180109345758175778699546764512708408467086687557057428750852986360764044122595087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P01AtanPositive_exact : atanP q11EdgeS000G022082P01AtanMagnitude = q11EdgeS000G022082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G022082P01AtanMagnitude q11EdgeS000G022082P01AtanReduced q11EdgeS000G022082P01AtanShifted q11EdgeS000G022082P01AtanPositive
    q11EdgeS000G022082P01AtanReduced_exact q11EdgeS000G022082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P01AtanMagnitude = N3.frac (725444127540087627169) (14115393975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14115393975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14115393974999999999 rfl
  have hInt7 : (1 : Int) * 14115393975000000000 < (725444127540087627169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 711328733565087627168 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G022082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G022082P01AtanShifted.lo = N3.frac (367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56b5db3e40d75c0a
  have hBridge24 : q11EdgeS000G022082P01AtanShifted.hi = N3.frac (367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f44ab9ebae33a23
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (367188126297246721013007797168180958961331099159707600328072241832156153537980415655496173938784884417166563572472713395009249867302520359693545936798379247 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558459649775165354716346589021673756902853830388510864138952048040557743145340684884710682661382120618548961137862763356210406225607959017971025127331328377850736565726221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P01AtanShifted.hi) = N3.frac (558459649775165354716346589021673756902853830388510864138952048040557743145340684884710682661382120618548961137862763356210406225607959017971025127331328377850736565726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (367188126280081295787135379350313615728372807187975730514310417431820183677281858084540088128780005464498871317489702724159038633309094443682857857085838097 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558459649775492759221508643865095380857153652911697268562726480310937806699413150166455180109345758175778699546764512708408467086687557057428750852986360764044122595087347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P01AtanShifted.lo) = N3.frac (558459649775492759221508643865095380857153652911697268562726480310937806699413150166455180109345758175778699546764512708408467086687557057428750852986360764044122595087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G022082P01AtanPositive.lo = N3.frac (558459649775165354716346589021673756902853830388510864138952048040557743145340684884710682661382120618548961137862763356210406225607959017971025127331328377850736565726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cbf2f2b90f3d7cb
  have hBridge46 : q11EdgeS000G022082P01AtanPositive.hi = N3.frac (558459649775492759221508643865095380857153652911697268562726480310937806699413150166455180109345758175778699546764512708408467086687557057428750852986360764044122595087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e19018d088f0740a
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (558459649775165354716346589021673756902853830388510864138952048040557743145340684884710682661382120618548961137862763356210406225607959017971025127331328377850736565726221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558459649775165354716346589021673756902853830388510864138952048040557743145340684884710682661382120618548961137862763356210406225607959017971025127331328377850736565726221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P01AtanShifted.hi) = q11EdgeS000G022082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (558459649775492759221508643865095380857153652911697268562726480310937806699413150166455180109345758175778699546764512708408467086687557057428750852986360764044122595087347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558459649775492759221508643865095380857153652911697268562726480310937806699413150166455180109345758175778699546764512708408467086687557057428750852986360764044122595087347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P01AtanShifted.lo) = q11EdgeS000G022082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G022082P01AtanValue_exact : atanI q11EdgeS000G022082P01AtanArgument = q11EdgeS000G022082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G022082P01AtanArgument q11EdgeS000G022082P01AtanMagnitude q11EdgeS000G022082P01AtanPositive q11EdgeS000G022082P01AtanValue
    q11EdgeS000G022082P01AtanMagnitude_exact q11EdgeS000G022082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P01AtanArgument = N3.frac (725444127540087627169) (14115393975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14115393975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14115393974999999999 rfl
  have hInt7 : (0 : Int) * 14115393975000000000 ≤ (725444127540087627169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 725444127540087627169 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G022082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P01AtanPositive.lo = N3.frac (558459649775165354716346589021673756902853830388510864138952048040557743145340684884710682661382120618548961137862763356210406225607959017971025127331328377850736565726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cbf2f2b90f3d7cb
  have hBridge10 : q11EdgeS000G022082P01AtanPositive.hi = N3.frac (558459649775492759221508643865095380857153652911697268562726480310937806699413150166455180109345758175778699546764512708408467086687557057428750852986360764044122595087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e19018d088f0740a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1705717679646 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (558459649775165354716346589021673756902853830388510864138952048040557743145340684884710682661382120618548961137862763356210406225607959017971025127331328377850736565726221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 83235354272690751324996196099730942607228386444786705363225184738370651872567505019367429792471875437046686368893547041101962721517406401861617905265745742201263275114496 rfl
  have hInt13 : (558459649775165354716346589021673756902853830388510864138952048040557743145340684884710682661382120618548961137862763356210406225607959017971025127331328377850736565726221 : Int) * 1099511627776 < ((1705717679646 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 276749704156707956035218964773313988573432358096252975892328671892221015263781531417929692543515313915642988158757681959411199683534858075890294998209454257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G022082P01AtanPositive.lo) = N3.frac (1705717679646) 1099511627776 := root129_rdn_cert (1705717679646 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1705717679648 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (558459649775492759221508643865095380857153652911697268562726480310937806699413150166455180109345758175778699546764512708408467086687557057428750852986360764044122595087347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 83235356255218759524275594696237708243158672160620363563518356624327080528357314523647294464242721250587730530485738956933845384407430878025167791277887210190240871350271 rfl
  have hInt17 : (558459649775492759221508643865095380857153652911697268562726480310937806699413150166455180109345758175778699546764512708408467086687557057428750852986360764044122595087347 : Int) * 1099511627776 ≤ (1705717679648 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 276749702174179947835939566176807222937502072380419317692035500006264586607991721913649827871744468102101943997165490043579317020644833599726745112197312789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G022082P01AtanPositive.hi) = N3.frac (1705717679648) 1099511627776 := root129_rup_cert (1705717679648 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G022082P01AtanValue.lo = N3.frac (852858839823) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G022082P01AtanValue.hi = N3.frac (53303677489) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705717679646 : Int) * 549755813888 = (852858839823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G022082P01AtanPositive.lo) = q11EdgeS000G022082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705717679648 : Int) * 34359738368 = (53303677489 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G022082P01AtanPositive.hi) = q11EdgeS000G022082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G022082P01 : EV := ⟨⟨((-583351549395 : Rat) / 1099511627776), ((-36459471837 : Rat) / 68719476736)⟩, ⟨((1558095123087 : Rat) / 2199023255552), ((1558095123089 : Rat) / 2199023255552)⟩, ⟨((852858839823 : Rat) / 549755813888), ((53303677489 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS000G022082P01AtU_exact : edge q11EdgeS000G022082P01U q11EdgeS000G022082Y = q11EdgeS000G022082P01 := by
  refine q11Edge082_exact q11EdgeS000G022082P01U q11EdgeS000G022082Y q11EdgeS000G022082P01LogArgument q11EdgeS000G022082P01AtanArgument q11EdgeS000G022082P01LogValue q11EdgeS000G022082P01AtanValue q11EdgeS000G022082P01
    q11EdgeS000G022082P01LogArgument_exact q11EdgeS000G022082P01AtanArgument_exact q11EdgeS000G022082P01LogValue_exact q11EdgeS000G022082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P01U = N3.frac (5078108892780613390183) (2500744682443615022500) := rfl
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
  have hInt17 : 0 < (2500744682443615022500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500744682443615022499 rfl
  have hInt18 : (0 : Int) * 2500744682443615022500 ≤ (5078108892780613390183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078108892780613390183 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G022082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000297872977446009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000297872977446008 rfl
  have hInt22 : (0 : Int) * 1000297872977446009 ≤ (39523103130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39523103130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G022082P01LogValue.lo = N3.frac (1558095123087) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G022082P01LogValue.hi = N3.frac (1558095123089) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1558095123087 : Int) * (2199023255552 : Int) = (1558095123087 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P01LogValue.lo) = N3.frac (1558095123087) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1558095123089 : Int) * (2199023255552 : Int) = (1558095123089 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P01LogValue.hi) = N3.frac (1558095123089) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G022082P01AtanValue.lo = N3.frac (852858839823) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G022082P01AtanValue.hi = N3.frac (53303677489) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1558095123087 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640928132465 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P01LogValue.lo) - (1 : Rat)) = N3.frac (-640928132465) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500744682443615022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1099839142578302145090744745984000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5078108892780613390183 : Int) * (-640928132465 : Int) * (1099839142578302145090744745984000 : Int) = (-650940569820757492225432510918219 : Int) * 2500744682443615022500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P01LogValue.lo) - (1 : Rat))) = N3.frac (-650940569820757492225432510918219) (1099839142578302145090744745984000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296246650696492754260721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39523103130000000 : Int) * (852858839823 : Int) * (4296246650696492754260721664 : Int) = (263340842825442030828046875 : Int) * 1000297872977446009 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G022082Y * q11EdgeS000G022082P01AtanValue.lo) = N3.frac (263340842825442030828046875) (4296246650696492754260721664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1099839142578302145090744745984000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296246650696492754260721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1099839142578302145090744745984000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-650940569820757492225432510918219 : Int) * 4296246650696492754260721664 + (263340842825442030828046875 : Int) * 1099839142578302145090744745984000) * (1099839142578302145090744745984000 : Int) = (-583525314057444332333452510918219 : Int) * 1099839142578302145090744745984000 * 4296246650696492754260721664 := rfl
  have hBridge57 : ((q11EdgeS000G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P01AtanValue.lo)) = N3.frac (-583525314057444332333452510918219) (1099839142578302145090744745984000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1558095123089 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640928132463 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P01LogValue.hi) - (1 : Rat)) = N3.frac (-640928132463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500744682443615022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5078108892780613390183 : Int) * (-640928132463 : Int) * (5499195712891510725453723729920000 : Int) = (-3254702849093631243341601327810729 : Int) * 2500744682443615022500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3254702849093631243341601327810729) (5499195712891510725453723729920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268515415668530797141295104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (39523103130000000 : Int) * (53303677489 : Int) * (268515415668530797141295104 : Int) = (16458802676609425316953125 : Int) * 1000297872977446009 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS000G022082Y * q11EdgeS000G022082P01AtanValue.hi) = N3.frac (16458802676609425316953125) (268515415668530797141295104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268515415668530797141295104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5499195712891510725453723729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3254702849093631243341601327810729 : Int) * 268515415668530797141295104 + (16458802676609425316953125 : Int) * 5499195712891510725453723729920000) * (5499195712891510725453723729920000 : Int) = (-2917626570276670212850401327810729 : Int) * 5499195712891510725453723729920000 * 268515415668530797141295104 := rfl
  have hBridge77 : ((q11EdgeS000G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P01AtanValue.hi)) = N3.frac (-2917626570276670212850401327810729) (5499195712891510725453723729920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1099839142578302145090744745984000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-583351549395 : Int) * 1099839142578302145090744745984000 ≤ (-583525314057444332333452510918219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 518638432678161746536718774829056 rfl
  have hInt80 : (-583525314057444332333452510918219 : Int) * 1099511627776 < ((-583351549395 : Int)+1) * 1099839142578302145090744745984000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 581200709900140398554025971154943 rfl
  have hBridge81 : (rdn ((q11EdgeS000G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P01AtanValue.lo))) = N3.frac (-583351549395) 1099511627776 := root129_rdn_cert (-583351549395 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5499195712891510725453723729920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-583351549392 : Int)-1) * 5499195712891510725453723729920000 < (-2917626570276670212850401327810729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3196241401630024054156650711351295 rfl
  have hInt84 : (-2917626570276670212850401327810729 : Int) * 1099511627776 ≤ (-583351549392 : Int) * 5499195712891510725453723729920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2302954311261486671297073018568704 rfl
  have hBridge85 : (rup ((q11EdgeS000G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P01AtanValue.hi))) = N3.frac (-583351549392) 1099511627776 := root129_rup_cert (-583351549392 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G022082P01.g.lo = N3.frac (-583351549395) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-583351549395 : Int) * 1099511627776 = (-583351549395 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P01AtanValue.lo))) = q11EdgeS000G022082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G022082P01.g.hi = N3.frac (-36459471837) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-583351549392 : Int) * 68719476736 = (-36459471837 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P01AtanValue.hi))) = q11EdgeS000G022082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G022082P01.l.lo = N3.frac (1558095123087) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1558095123087 : Int) * 2199023255552 = (1558095123087 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P01LogValue.lo) = q11EdgeS000G022082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G022082P01.l.hi = N3.frac (1558095123089) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1558095123089 : Int) * 2199023255552 = (1558095123089 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P01LogValue.hi) = q11EdgeS000G022082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G022082P01.a.lo = N3.frac (852858839823) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (852858839823 : Int) * 549755813888 = (852858839823 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G022082P01AtanValue.lo = q11EdgeS000G022082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G022082P01.a.hi = N3.frac (53303677489) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (53303677489 : Int) * 34359738368 = (53303677489 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS000G022082P01AtanValue.hi = q11EdgeS000G022082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G022082P01_exact : edge (q11EdgeS000G022082X - pinnedEdge 1) q11EdgeS000G022082Y = q11EdgeS000G022082P01 := by
  rw [q11EdgeS000G022082P01U_exact]
  exact q11EdgeS000G022082P01AtU_exact

end Li2Lean.P0.Q11Data
end
