/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G030.Coordinates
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
def q11EdgeS003G030082F01U : Rat := ((1206909438085544981 : Rat) / 316118710728845000)
def q11EdgeS003G030082F01LogArgument : Rat := ((1474143153116922435509610940399290361 : Rat) / 99931039272867182911115034025000000)
def q11EdgeS003G030082F01AtanArgument : Rat := ((1206909438085544981 : Rat) / 132335790234375000)
theorem q11EdgeS003G030082F01U_exact : q11EdgeS003G030082X + frequencyEdge 1 = q11EdgeS003G030082F01U := by
  have hBridge1 : q11EdgeS003G030082X = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732731371992277481 : Int) * 2 + (3 : Int) * 316118710728845000) * (316118710728845000 : Int) = (1206909438085544981 : Int) * 316118710728845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G030082X + frequencyEdge 1) = N3.frac (1206909438085544981) (316118710728845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G030082F01U = N3.frac (1206909438085544981) (316118710728845000) := rfl
  have hInt9 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1206909438085544981 : Int) * 316118710728845000 = (1206909438085544981 : Int) * 316118710728845000 := rfl
  have hBridge12 : (q11EdgeS003G030082X + frequencyEdge 1) = q11EdgeS003G030082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G030082F01LogArgument_exact : q11EdgeS003G030082F01U ^ 2 + q11EdgeS003G030082Y ^ 2 = q11EdgeS003G030082F01LogArgument := by
  have hBridge1 : q11EdgeS003G030082F01U = N3.frac (1206909438085544981) (316118710728845000) := rfl
  have hInt2 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1206909438085544981 : Int) * (1206909438085544981 : Int) * (99931039272867182911115034025000000 : Int) = (1456630391739965933892179299774290361 : Int) * 316118710728845000 * 316118710728845000 := rfl
  have hBridge6 : (q11EdgeS003G030082F01U * q11EdgeS003G030082F01U) = N3.frac (1456630391739965933892179299774290361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F01U ^ 2) = (q11EdgeS003G030082F01U * q11EdgeS003G030082F01U) := pow_two q11EdgeS003G030082F01U
  have hBridge8 : (q11EdgeS003G030082F01U ^ 2) = N3.frac (1456630391739965933892179299774290361) (99931039272867182911115034025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt10 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26467158046875 : Int) * (26467158046875 : Int) * (3997241570914687316444601361 : Int) = (700510455078260064697265625 : Int) * 63223742145769 * 63223742145769 := rfl
  have hBridge14 : (q11EdgeS003G030082Y * q11EdgeS003G030082Y) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G030082Y ^ 2) = (q11EdgeS003G030082Y * q11EdgeS003G030082Y) := pow_two q11EdgeS003G030082Y
  have hBridge16 : (q11EdgeS003G030082Y ^ 2) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := hBridge15.trans hBridge14
  have hInt17 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1456630391739965933892179299774290361 : Int) * 3997241570914687316444601361 + (700510455078260064697265625 : Int) * 99931039272867182911115034025000000) * (99931039272867182911115034025000000 : Int) = (1474143153116922435509610940399290361 : Int) * 99931039272867182911115034025000000 * 3997241570914687316444601361 := rfl
  have hBridge21 : ((q11EdgeS003G030082F01U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = N3.frac (1474143153116922435509610940399290361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G030082F01LogArgument = N3.frac (1474143153116922435509610940399290361) (99931039272867182911115034025000000) := rfl
  have hInt23 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1474143153116922435509610940399290361 : Int) * 99931039272867182911115034025000000 = (1474143153116922435509610940399290361 : Int) * 99931039272867182911115034025000000 := rfl
  have hBridge26 : ((q11EdgeS003G030082F01U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = q11EdgeS003G030082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G030082F01AtanArgument_exact : q11EdgeS003G030082F01U / q11EdgeS003G030082Y = q11EdgeS003G030082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G030082F01U = N3.frac (1206909438085544981) (316118710728845000) := rfl
  have hBridge2 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26467158046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1206909438085544981 : Int) * 63223742145769 * (132335790234375000 : Int) = (1206909438085544981 : Int) * 316118710728845000 * (26467158046875 : Int) := rfl
  have hBridge8 : (q11EdgeS003G030082F01U / q11EdgeS003G030082Y) = N3.frac (1206909438085544981) (132335790234375000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G030082F01AtanArgument = N3.frac (1206909438085544981) (132335790234375000) := rfl
  have hInt10 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1206909438085544981 : Int) * 132335790234375000 = (1206909438085544981 : Int) * 132335790234375000 := rfl
  have hBridge13 : (q11EdgeS003G030082F01U / q11EdgeS003G030082Y) = q11EdgeS003G030082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G030082F01LogK : Int := 4
def q11EdgeS003G030082F01LogDown : Rat := ((506861265795 : Rat) / 549755813888)
def q11EdgeS003G030082F01LogUp : Rat := ((1013722531591 : Rat) / 1099511627776)
def q11EdgeS003G030082F01LogY : Rat := ((-42894548093 : Rat) / 1056617079683)
theorem q11EdgeS003G030082F01LogK_exact : logRed q11EdgeS003G030082F01LogArgument = q11EdgeS003G030082F01LogK := by
  have hBridge1 : q11EdgeS003G030082F01LogArgument = N3.frac (1474143153116922435509610940399290361) (99931039272867182911115034025000000) := rfl
  have hInt2 : (99931039272867182911115034025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6742687272784796116256365594456759 : Int) * 1474143153116922435509610940399290361 + (99465454868766684073813661966952596 : Int) * 99931039272867182911115034025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G030082F01LogArgument.num = (1474143153116922435509610940399290361 : Int) ∧ q11EdgeS003G030082F01LogArgument.den = (99931039272867182911115034025000000 : Nat) := N3.canonical hInt2 (-6742687272784796116256365594456759) (99465454868766684073813661966952596) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 120 ≤ 1474143153116922435509610940399290361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1474143153116922435509610940399290361 : Nat) < 2 ^ (120 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1474143153116922435509610940399290361 = 120 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 99931039272867182911115034025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99931039272867182911115034025000000 : Nat) < 2 ^ (116 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99931039272867182911115034025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1598896628365874926577840544400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1474143153116922435509610940399290361 : Int) * 1 * (1598896628365874926577840544400000000 : Int) = (1474143153116922435509610940399290361 : Int) * 99931039272867182911115034025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G030082F01LogArgument / pow2z (4 : Int)) = N3.frac (1474143153116922435509610940399290361) (1598896628365874926577840544400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1598896628365874926577840544400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1598896628365874926577840544399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1474143153116922435509610940399290361 : Int) * 3 ≤ (4 : Int) * 1598896628365874926577840544400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1973157054112732399782529356402128917 rfl
  have hBridge42 : (q11EdgeS003G030082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1598896628365874926577840544400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1598896628365874926577840544399999999 rfl
  have hInt45 : (2 : Int) * 1598896628365874926577840544400000000 ≤ (1474143153116922435509610940399290361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1224636202619017453373151732397871083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G030082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (120 : Int) - 116 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G030082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G030082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1474143153116922435509610940399290361 : Int) - (Nat.log2 99931039272867182911115034025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G030082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G030082F01LogDown_exact : rdn (q11EdgeS003G030082F01LogArgument / pow2z q11EdgeS003G030082F01LogK) = q11EdgeS003G030082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G030082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G030082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F01LogArgument = N3.frac (1474143153116922435509610940399290361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1598896628365874926577840544400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1474143153116922435509610940399290361 : Int) * 1 * (1598896628365874926577840544400000000 : Int) = (1474143153116922435509610940399290361 : Int) * 99931039272867182911115034025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F01LogArgument / pow2z q11EdgeS003G030082F01LogK) = N3.frac (1474143153116922435509610940399290361) (1598896628365874926577840544400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1598896628365874926577840544400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1013722531590 : Int) * 1598896628365874926577840544400000000 ≤ (1474143153116922435509610940399290361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 662459782912817306370066622376667136 rfl
  have hInt18 : (1474143153116922435509610940399290361 : Int) * 1099511627776 < ((1013722531590 : Int)+1) * 1598896628365874926577840544400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 936436845453057620207773922023332863 rfl
  have hBridge19 : (rdn (q11EdgeS003G030082F01LogArgument / pow2z q11EdgeS003G030082F01LogK)) = N3.frac (1013722531590) 1099511627776 := root129_rdn_cert (1013722531590 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082F01LogDown = N3.frac (506861265795) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1013722531590 : Int) * 549755813888 = (506861265795 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G030082F01LogArgument / pow2z q11EdgeS003G030082F01LogK)) = q11EdgeS003G030082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082F01LogUp_exact : rup (q11EdgeS003G030082F01LogArgument / pow2z q11EdgeS003G030082F01LogK) = q11EdgeS003G030082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G030082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G030082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F01LogArgument = N3.frac (1474143153116922435509610940399290361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1598896628365874926577840544400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1474143153116922435509610940399290361 : Int) * 1 * (1598896628365874926577840544400000000 : Int) = (1474143153116922435509610940399290361 : Int) * 99931039272867182911115034025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F01LogArgument / pow2z q11EdgeS003G030082F01LogK) = N3.frac (1474143153116922435509610940399290361) (1598896628365874926577840544400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1598896628365874926577840544400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1013722531591 : Int)-1) * 1598896628365874926577840544400000000 < (1474143153116922435509610940399290361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662459782912817306370066622376667135 rfl
  have hInt18 : (1474143153116922435509610940399290361 : Int) * 1099511627776 ≤ (1013722531591 : Int) * 1598896628365874926577840544400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 936436845453057620207773922023332864 rfl
  have hBridge19 : (rup (q11EdgeS003G030082F01LogArgument / pow2z q11EdgeS003G030082F01LogK)) = N3.frac (1013722531591) 1099511627776 := root129_rup_cert (1013722531591 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082F01LogUp = N3.frac (1013722531591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1013722531591 : Int) * 1099511627776 = (1013722531591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G030082F01LogArgument / pow2z q11EdgeS003G030082F01LogK)) = q11EdgeS003G030082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082F01LogY_exact : logCoordinate q11EdgeS003G030082F01LogDown = q11EdgeS003G030082F01LogY := by
  have hBridge1 : q11EdgeS003G030082F01LogDown = N3.frac (506861265795) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((506861265795 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-42894548093 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G030082F01LogDown - (1 : Rat)) = N3.frac (-42894548093) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((506861265795 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1056617079683 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G030082F01LogDown + (1 : Rat)) = N3.frac (1056617079683) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-42894548093 : Int) * 549755813888 * (1056617079683 : Int) = (-42894548093 : Int) * 549755813888 * (1056617079683 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G030082F01LogDown - (1 : Rat)) / (q11EdgeS003G030082F01LogDown + (1 : Rat))) = N3.frac (-42894548093) (1056617079683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G030082F01LogDown = ((q11EdgeS003G030082F01LogDown - (1 : Rat)) / (q11EdgeS003G030082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G030082F01LogDown = N3.frac (-42894548093) (1056617079683) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G030082F01LogY = N3.frac (-42894548093) (1056617079683) := rfl
  have hInt23 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-42894548093 : Int) * 1056617079683 = (-42894548093 : Int) * 1056617079683 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G030082F01LogDown = q11EdgeS003G030082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G030082F01LogH0 : Rat := ((6013374532725259353134396220488611780018108117732177127181256911006784639890524906515802748517955387240782269561848026930252 : Rat) / 6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785)
def q11EdgeS003G030082F01LogH1 : Rat := ((1796191894182623827572946332567575054859115993445241952307266671342340326635839037666333288634892483 : Rat) / 5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065)
def q11EdgeS003G030082F01LogH2 : Rat := ((965496245254120889344886390971539838517723696155348862312507522619738136672 : Rat) / 4821797842532677114418572379216011461993521760543041900695069457321970135585)
def q11EdgeS003G030082F01LogH3 : Rat := ((123555697882947781729819750682599114117026796417439 : Rat) / 863781186782431778513700684828871483643076846230853)
def q11EdgeS003G030082F01LogH4 : Rat := ((12297395664161067094615220 : Rat) / 110527525654705285966668411)
def q11EdgeS003G030082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082F01LogP1 : Rat := ((1839942256102689936649 : Rat) / 1116439653077831171380489)
def q11EdgeS003G030082F01LogP2 : Rat := ((3385387505792256643423461503376975633349201 : Rat) / 1246437498964548020943291031499093049990009879121)
def q11EdgeS003G030082F01LogP3 : Rat := ((6228917525189262984333674277120488809543629651091302102384767449 : Rat) / 1391572248927179542400742389384130292061622441715163607704204749587870169)
def q11EdgeS003G030082F01LogP4 : Rat := ((11460848564374316508425724583810467055049364136649372007711455786757237225160407338401 : Rat) / 1553606438824997648781167431080756855319687313887596412518315570540797427703362220615177031732641)
def q11EdgeS003G030082F01LogP5 : Rat := ((21087299564386154957990251859743804361914621993858258611612121947927889318602484983890478151099433394958249 : Rat) / 1734507833581265111729082031069671112825657625085465157913441789254542133733839044708355686578223863525276701579531841449)
def q11EdgeS003G030082F01LogP6 : Rat := ((38799413535609932664935468782033927199520475774062044894977122097729462696780936419413142986462287347931939155897801585809967601 : Rat) / 1936473323984248145096086711174781106357098626662982960097875527662286792027030641721062886021396368403408970669215374361594096956056497600088561)
theorem q11EdgeS003G030082F01LogH6_exact : hsum (q11EdgeS003G030082F01LogY ^ 2) 6 0 = q11EdgeS003G030082F01LogH6 := by
  have hBridge1 : q11EdgeS003G030082F01LogY = N3.frac (-42894548093) (1056617079683) := rfl
  have hInt2 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42894548093 : Int) * (-42894548093 : Int) * (1116439653077831171380489 : Int) = (1839942256102689936649 : Int) * 1056617079683 * 1056617079683 := rfl
  have hBridge6 : (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) = N3.frac (1839942256102689936649) (1116439653077831171380489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F01LogY ^ 2) = (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) := pow_two q11EdgeS003G030082F01LogY
  have hBridge8 : (q11EdgeS003G030082F01LogY ^ 2) = N3.frac (1839942256102689936649) (1116439653077831171380489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G030082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G030082F01LogH5_exact : hsum (q11EdgeS003G030082F01LogY ^ 2) 5 1 = q11EdgeS003G030082F01LogH5 := by
  have hBridge1 : q11EdgeS003G030082F01LogY = N3.frac (-42894548093) (1056617079683) := rfl
  have hInt2 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42894548093 : Int) * (-42894548093 : Int) * (1116439653077831171380489 : Int) = (1839942256102689936649 : Int) * 1056617079683 * 1056617079683 := rfl
  have hBridge6 : (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) = N3.frac (1839942256102689936649) (1116439653077831171380489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F01LogY ^ 2) = (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) := pow_two q11EdgeS003G030082F01LogY
  have hBridge8 : (q11EdgeS003G030082F01LogY ^ 2) = N3.frac (1839942256102689936649) (1116439653077831171380489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1839942256102689936649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1116439653077831171380489 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH6)) = q11EdgeS003G030082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F01LogY ^ 2) 5 0 q11EdgeS003G030082F01LogH6 q11EdgeS003G030082F01LogH5 q11EdgeS003G030082F01LogH6_exact hBridge32
theorem q11EdgeS003G030082F01LogH4_exact : hsum (q11EdgeS003G030082F01LogY ^ 2) 4 2 = q11EdgeS003G030082F01LogH4 := by
  have hBridge1 : q11EdgeS003G030082F01LogY = N3.frac (-42894548093) (1056617079683) := rfl
  have hInt2 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42894548093 : Int) * (-42894548093 : Int) * (1116439653077831171380489 : Int) = (1839942256102689936649 : Int) * 1056617079683 * 1056617079683 := rfl
  have hBridge6 : (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) = N3.frac (1839942256102689936649) (1116439653077831171380489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F01LogY ^ 2) = (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) := pow_two q11EdgeS003G030082F01LogY
  have hBridge8 : (q11EdgeS003G030082F01LogY ^ 2) = N3.frac (1839942256102689936649) (1116439653077831171380489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F01LogH4 = N3.frac (12297395664161067094615220) (110527525654705285966668411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12280836183856142885185379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1839942256102689936649 : Int) * (1 : Int) * (12280836183856142885185379 : Int) = (1839942256102689936649 : Int) * 1116439653077831171380489 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH5) = N3.frac (1839942256102689936649) (12280836183856142885185379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12280836183856142885185379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (110527525654705285966668411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12280836183856142885185379 + (1839942256102689936649 : Int) * 9) * (110527525654705285966668411 : Int) = (12297395664161067094615220 : Int) * 9 * 12280836183856142885185379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH5)) = N3.frac (12297395664161067094615220) (110527525654705285966668411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110527525654705285966668411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110527525654705285966668411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12297395664161067094615220 : Int) * 110527525654705285966668411 = (12297395664161067094615220 : Int) * 110527525654705285966668411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH5)) = q11EdgeS003G030082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F01LogY ^ 2) 4 1 q11EdgeS003G030082F01LogH5 q11EdgeS003G030082F01LogH4 q11EdgeS003G030082F01LogH5_exact hBridge32
theorem q11EdgeS003G030082F01LogH3_exact : hsum (q11EdgeS003G030082F01LogY ^ 2) 3 3 = q11EdgeS003G030082F01LogH3 := by
  have hBridge1 : q11EdgeS003G030082F01LogY = N3.frac (-42894548093) (1056617079683) := rfl
  have hInt2 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42894548093 : Int) * (-42894548093 : Int) * (1116439653077831171380489 : Int) = (1839942256102689936649 : Int) * 1056617079683 * 1056617079683 := rfl
  have hBridge6 : (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) = N3.frac (1839942256102689936649) (1116439653077831171380489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F01LogY ^ 2) = (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) := pow_two q11EdgeS003G030082F01LogY
  have hBridge8 : (q11EdgeS003G030082F01LogY ^ 2) = N3.frac (1839942256102689936649) (1116439653077831171380489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F01LogH3 = N3.frac (123555697882947781729819750682599114117026796417439) (863781186782431778513700684828871483643076846230853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F01LogH4 = N3.frac (12297395664161067094615220) (110527525654705285966668411) := rfl
  have hInt19 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (110527525654705285966668411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (123397312397490254073385812118410211949010978032979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1839942256102689936649 : Int) * (12297395664161067094615220 : Int) * (123397312397490254073385812118410211949010978032979 : Int) = (22626497922503950919134080598414595430831197780 : Int) * 1116439653077831171380489 * 110527525654705285966668411 := rfl
  have hBridge23 : ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH4) = N3.frac (22626497922503950919134080598414595430831197780) (123397312397490254073385812118410211949010978032979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123397312397490254073385812118410211949010978032979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (863781186782431778513700684828871483643076846230853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 123397312397490254073385812118410211949010978032979 + (22626497922503950919134080598414595430831197780 : Int) * 7) * (863781186782431778513700684828871483643076846230853 : Int) = (123555697882947781729819750682599114117026796417439 : Int) * 7 * 123397312397490254073385812118410211949010978032979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH4)) = N3.frac (123555697882947781729819750682599114117026796417439) (863781186782431778513700684828871483643076846230853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (863781186782431778513700684828871483643076846230853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (863781186782431778513700684828871483643076846230853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123555697882947781729819750682599114117026796417439 : Int) * 863781186782431778513700684828871483643076846230853 = (123555697882947781729819750682599114117026796417439 : Int) * 863781186782431778513700684828871483643076846230853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH4)) = q11EdgeS003G030082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F01LogY ^ 2) 3 2 q11EdgeS003G030082F01LogH4 q11EdgeS003G030082F01LogH3 q11EdgeS003G030082F01LogH4_exact hBridge32
theorem q11EdgeS003G030082F01LogH2_exact : hsum (q11EdgeS003G030082F01LogY ^ 2) 2 4 = q11EdgeS003G030082F01LogH2 := by
  have hBridge1 : q11EdgeS003G030082F01LogY = N3.frac (-42894548093) (1056617079683) := rfl
  have hInt2 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42894548093 : Int) * (-42894548093 : Int) * (1116439653077831171380489 : Int) = (1839942256102689936649 : Int) * 1056617079683 * 1056617079683 := rfl
  have hBridge6 : (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) = N3.frac (1839942256102689936649) (1116439653077831171380489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F01LogY ^ 2) = (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) := pow_two q11EdgeS003G030082F01LogY
  have hBridge8 : (q11EdgeS003G030082F01LogY ^ 2) = N3.frac (1839942256102689936649) (1116439653077831171380489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F01LogH2 = N3.frac (965496245254120889344886390971539838517723696155348862312507522619738136672) (4821797842532677114418572379216011461993521760543041900695069457321970135585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F01LogH3 = N3.frac (123555697882947781729819750682599114117026796417439) (863781186782431778513700684828871483643076846230853) := rfl
  have hInt19 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (863781186782431778513700684828871483643076846230853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (964359568506535422883714475843202292398704352108608380139013891464394027117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1839942256102689936649 : Int) * (123555697882947781729819750682599114117026796417439 : Int) * (964359568506535422883714475843202292398704352108608380139013891464394027117 : Int) = (227335349517093292234383025667509223803868809348096434698726231068821911 : Int) * 1116439653077831171380489 * 863781186782431778513700684828871483643076846230853 := rfl
  have hBridge23 : ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH3) = N3.frac (227335349517093292234383025667509223803868809348096434698726231068821911) (964359568506535422883714475843202292398704352108608380139013891464394027117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (964359568506535422883714475843202292398704352108608380139013891464394027117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4821797842532677114418572379216011461993521760543041900695069457321970135585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 964359568506535422883714475843202292398704352108608380139013891464394027117 + (227335349517093292234383025667509223803868809348096434698726231068821911 : Int) * 5) * (4821797842532677114418572379216011461993521760543041900695069457321970135585 : Int) = (965496245254120889344886390971539838517723696155348862312507522619738136672 : Int) * 5 * 964359568506535422883714475843202292398704352108608380139013891464394027117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH3)) = N3.frac (965496245254120889344886390971539838517723696155348862312507522619738136672) (4821797842532677114418572379216011461993521760543041900695069457321970135585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4821797842532677114418572379216011461993521760543041900695069457321970135585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4821797842532677114418572379216011461993521760543041900695069457321970135585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (965496245254120889344886390971539838517723696155348862312507522619738136672 : Int) * 4821797842532677114418572379216011461993521760543041900695069457321970135585 = (965496245254120889344886390971539838517723696155348862312507522619738136672 : Int) * 4821797842532677114418572379216011461993521760543041900695069457321970135585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH3)) = q11EdgeS003G030082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F01LogY ^ 2) 2 3 q11EdgeS003G030082F01LogH3 q11EdgeS003G030082F01LogH2 q11EdgeS003G030082F01LogH3_exact hBridge32
theorem q11EdgeS003G030082F01LogH1_exact : hsum (q11EdgeS003G030082F01LogY ^ 2) 1 5 = q11EdgeS003G030082F01LogH1 := by
  have hBridge1 : q11EdgeS003G030082F01LogY = N3.frac (-42894548093) (1056617079683) := rfl
  have hInt2 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42894548093 : Int) * (-42894548093 : Int) * (1116439653077831171380489 : Int) = (1839942256102689936649 : Int) * 1056617079683 * 1056617079683 := rfl
  have hBridge6 : (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) = N3.frac (1839942256102689936649) (1116439653077831171380489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F01LogY ^ 2) = (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) := pow_two q11EdgeS003G030082F01LogY
  have hBridge8 : (q11EdgeS003G030082F01LogY ^ 2) = N3.frac (1839942256102689936649) (1116439653077831171380489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F01LogH1 = N3.frac (1796191894182623827572946332567575054859115993445241952307266671342340326635839037666333288634892483) (5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F01LogH2 = N3.frac (965496245254120889344886390971539838517723696155348862312507522619738136672) (4821797842532677114418572379216011461993521760543041900695069457321970135585) := rfl
  have hInt19 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4821797842532677114418572379216011461993521760543041900695069457321970135585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1839942256102689936649 : Int) * (965496245254120889344886390971539838517723696155348862312507522619738136672 : Int) * (5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065 : Int) = (1776457339751543230697949669300886964877145905068095848612187367719297638455672855803816983692128 : Int) * 1116439653077831171380489 * 4821797842532677114418572379216011461993521760543041900695069457321970135585 := rfl
  have hBridge23 : ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH2) = N3.frac (1776457339751543230697949669300886964877145905068095848612187367719297638455672855803816983692128) (5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065 + (1776457339751543230697949669300886964877145905068095848612187367719297638455672855803816983692128 : Int) * 3) * (5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065 : Int) = (1796191894182623827572946332567575054859115993445241952307266671342340326635839037666333288634892483 : Int) * 3 * 5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH2)) = N3.frac (1796191894182623827572946332567575054859115993445241952307266671342340326635839037666333288634892483) (5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1796191894182623827572946332567575054859115993445241952307266671342340326635839037666333288634892483 : Int) * 5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065 = (1796191894182623827572946332567575054859115993445241952307266671342340326635839037666333288634892483 : Int) * 5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH2)) = q11EdgeS003G030082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F01LogY ^ 2) 1 4 q11EdgeS003G030082F01LogH2 q11EdgeS003G030082F01LogH1 q11EdgeS003G030082F01LogH2_exact hBridge32
theorem q11EdgeS003G030082F01LogH0_exact : hsum (q11EdgeS003G030082F01LogY ^ 2) 0 6 = q11EdgeS003G030082F01LogH0 := by
  have hBridge1 : q11EdgeS003G030082F01LogY = N3.frac (-42894548093) (1056617079683) := rfl
  have hInt2 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42894548093 : Int) * (-42894548093 : Int) * (1116439653077831171380489 : Int) = (1839942256102689936649 : Int) * 1056617079683 * 1056617079683 := rfl
  have hBridge6 : (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) = N3.frac (1839942256102689936649) (1116439653077831171380489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F01LogY ^ 2) = (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) := pow_two q11EdgeS003G030082F01LogY
  have hBridge8 : (q11EdgeS003G030082F01LogY ^ 2) = N3.frac (1839942256102689936649) (1116439653077831171380489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F01LogH0 = N3.frac (6013374532725259353134396220488611780018108117732177127181256911006784639890524906515802748517955387240782269561848026930252) (6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F01LogH1 = N3.frac (1796191894182623827572946332567575054859115993445241952307266671342340326635839037666333288634892483) (5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065) := rfl
  have hInt19 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1839942256102689936649 : Int) * (1796191894182623827572946332567575054859115993445241952307266671342340326635839037666333288634892483 : Int) * (6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785 : Int) = (3304889366175740993126982832201374077204446811040355011181111239796146502772616601350294524409700125698498588770196309467 : Int) * 1116439653077831171380489 * 5383246310528616853026745148694822503682716542620521569375963451923863086992150094431588414953601065 := rfl
  have hBridge23 : ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH1) = N3.frac (3304889366175740993126982832201374077204446811040355011181111239796146502772616601350294524409700125698498588770196309467) (6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785 + (3304889366175740993126982832201374077204446811040355011181111239796146502772616601350294524409700125698498588770196309467 : Int) * 1) * (6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785 : Int) = (6013374532725259353134396220488611780018108117732177127181256911006784639890524906515802748517955387240782269561848026930252 : Int) * 1 * 6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH1)) = N3.frac (6013374532725259353134396220488611780018108117732177127181256911006784639890524906515802748517955387240782269561848026930252) (6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6013374532725259353134396220488611780018108117732177127181256911006784639890524906515802748517955387240782269561848026930252 : Int) * 6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785 = (6013374532725259353134396220488611780018108117732177127181256911006784639890524906515802748517955387240782269561848026930252 : Int) * 6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082F01LogY ^ 2) * q11EdgeS003G030082F01LogH1)) = q11EdgeS003G030082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F01LogY ^ 2) 0 5 q11EdgeS003G030082F01LogH1 q11EdgeS003G030082F01LogH0 q11EdgeS003G030082F01LogH1_exact hBridge32
theorem q11EdgeS003G030082F01LogP0_exact : (q11EdgeS003G030082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G030082F01LogP0 := by
  have hBridge1 : q11EdgeS003G030082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G030082F01LogP1_exact : (q11EdgeS003G030082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G030082F01LogP1 := by
  have hBridge1 : q11EdgeS003G030082F01LogP1 = N3.frac (1839942256102689936649) (1116439653077831171380489) := rfl
  have hBridge2 : q11EdgeS003G030082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082F01LogY = N3.frac (-42894548093) (1056617079683) := rfl
  have hInt4 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42894548093 : Int) * (-42894548093 : Int) * (1116439653077831171380489 : Int) = (1839942256102689936649 : Int) * 1056617079683 * 1056617079683 := rfl
  have hBridge8 : (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) = N3.frac (1839942256102689936649) (1116439653077831171380489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F01LogY ^ 2) = (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) := pow_two q11EdgeS003G030082F01LogY
  have hBridge10 : (q11EdgeS003G030082F01LogY ^ 2) = N3.frac (1839942256102689936649) (1116439653077831171380489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1839942256102689936649 : Int) * (1116439653077831171380489 : Int) = (1839942256102689936649 : Int) * 1 * 1116439653077831171380489 := rfl
  have hBridge15 : (q11EdgeS003G030082F01LogP0 * (q11EdgeS003G030082F01LogY ^ 2)) = N3.frac (1839942256102689936649) (1116439653077831171380489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1839942256102689936649 : Int) * 1116439653077831171380489 = (1839942256102689936649 : Int) * 1116439653077831171380489 := rfl
  have hBridge19 : (q11EdgeS003G030082F01LogP0 * (q11EdgeS003G030082F01LogY ^ 2)) = q11EdgeS003G030082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F01LogY ^ 2) 0 q11EdgeS003G030082F01LogP0 q11EdgeS003G030082F01LogP1 q11EdgeS003G030082F01LogP0_exact hBridge19
theorem q11EdgeS003G030082F01LogP2_exact : (q11EdgeS003G030082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G030082F01LogP2 := by
  have hBridge1 : q11EdgeS003G030082F01LogP2 = N3.frac (3385387505792256643423461503376975633349201) (1246437498964548020943291031499093049990009879121) := rfl
  have hBridge2 : q11EdgeS003G030082F01LogP1 = N3.frac (1839942256102689936649) (1116439653077831171380489) := rfl
  have hBridge3 : q11EdgeS003G030082F01LogY = N3.frac (-42894548093) (1056617079683) := rfl
  have hInt4 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42894548093 : Int) * (-42894548093 : Int) * (1116439653077831171380489 : Int) = (1839942256102689936649 : Int) * 1056617079683 * 1056617079683 := rfl
  have hBridge8 : (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) = N3.frac (1839942256102689936649) (1116439653077831171380489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F01LogY ^ 2) = (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) := pow_two q11EdgeS003G030082F01LogY
  have hBridge10 : (q11EdgeS003G030082F01LogY ^ 2) = N3.frac (1839942256102689936649) (1116439653077831171380489) := hBridge9.trans hBridge8
  have hInt11 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1246437498964548020943291031499093049990009879121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1839942256102689936649 : Int) * (1839942256102689936649 : Int) * (1246437498964548020943291031499093049990009879121 : Int) = (3385387505792256643423461503376975633349201 : Int) * 1116439653077831171380489 * 1116439653077831171380489 := rfl
  have hBridge15 : (q11EdgeS003G030082F01LogP1 * (q11EdgeS003G030082F01LogY ^ 2)) = N3.frac (3385387505792256643423461503376975633349201) (1246437498964548020943291031499093049990009879121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1246437498964548020943291031499093049990009879121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1246437498964548020943291031499093049990009879121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3385387505792256643423461503376975633349201 : Int) * 1246437498964548020943291031499093049990009879121 = (3385387505792256643423461503376975633349201 : Int) * 1246437498964548020943291031499093049990009879121 := rfl
  have hBridge19 : (q11EdgeS003G030082F01LogP1 * (q11EdgeS003G030082F01LogY ^ 2)) = q11EdgeS003G030082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F01LogY ^ 2) 1 q11EdgeS003G030082F01LogP1 q11EdgeS003G030082F01LogP2 q11EdgeS003G030082F01LogP1_exact hBridge19
theorem q11EdgeS003G030082F01LogP3_exact : (q11EdgeS003G030082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G030082F01LogP3 := by
  have hBridge1 : q11EdgeS003G030082F01LogP3 = N3.frac (6228917525189262984333674277120488809543629651091302102384767449) (1391572248927179542400742389384130292061622441715163607704204749587870169) := rfl
  have hBridge2 : q11EdgeS003G030082F01LogP2 = N3.frac (3385387505792256643423461503376975633349201) (1246437498964548020943291031499093049990009879121) := rfl
  have hBridge3 : q11EdgeS003G030082F01LogY = N3.frac (-42894548093) (1056617079683) := rfl
  have hInt4 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42894548093 : Int) * (-42894548093 : Int) * (1116439653077831171380489 : Int) = (1839942256102689936649 : Int) * 1056617079683 * 1056617079683 := rfl
  have hBridge8 : (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) = N3.frac (1839942256102689936649) (1116439653077831171380489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F01LogY ^ 2) = (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) := pow_two q11EdgeS003G030082F01LogY
  have hBridge10 : (q11EdgeS003G030082F01LogY ^ 2) = N3.frac (1839942256102689936649) (1116439653077831171380489) := hBridge9.trans hBridge8
  have hInt11 : (1246437498964548020943291031499093049990009879121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1391572248927179542400742389384130292061622441715163607704204749587870169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3385387505792256643423461503376975633349201 : Int) * (1839942256102689936649 : Int) * (1391572248927179542400742389384130292061622441715163607704204749587870169 : Int) = (6228917525189262984333674277120488809543629651091302102384767449 : Int) * 1246437498964548020943291031499093049990009879121 * 1116439653077831171380489 := rfl
  have hBridge15 : (q11EdgeS003G030082F01LogP2 * (q11EdgeS003G030082F01LogY ^ 2)) = N3.frac (6228917525189262984333674277120488809543629651091302102384767449) (1391572248927179542400742389384130292061622441715163607704204749587870169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1391572248927179542400742389384130292061622441715163607704204749587870169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1391572248927179542400742389384130292061622441715163607704204749587870169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6228917525189262984333674277120488809543629651091302102384767449 : Int) * 1391572248927179542400742389384130292061622441715163607704204749587870169 = (6228917525189262984333674277120488809543629651091302102384767449 : Int) * 1391572248927179542400742389384130292061622441715163607704204749587870169 := rfl
  have hBridge19 : (q11EdgeS003G030082F01LogP2 * (q11EdgeS003G030082F01LogY ^ 2)) = q11EdgeS003G030082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F01LogY ^ 2) 2 q11EdgeS003G030082F01LogP2 q11EdgeS003G030082F01LogP3 q11EdgeS003G030082F01LogP2_exact hBridge19
theorem q11EdgeS003G030082F01LogP4_exact : (q11EdgeS003G030082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G030082F01LogP4 := by
  have hBridge1 : q11EdgeS003G030082F01LogP4 = N3.frac (11460848564374316508425724583810467055049364136649372007711455786757237225160407338401) (1553606438824997648781167431080756855319687313887596412518315570540797427703362220615177031732641) := rfl
  have hBridge2 : q11EdgeS003G030082F01LogP3 = N3.frac (6228917525189262984333674277120488809543629651091302102384767449) (1391572248927179542400742389384130292061622441715163607704204749587870169) := rfl
  have hBridge3 : q11EdgeS003G030082F01LogY = N3.frac (-42894548093) (1056617079683) := rfl
  have hInt4 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42894548093 : Int) * (-42894548093 : Int) * (1116439653077831171380489 : Int) = (1839942256102689936649 : Int) * 1056617079683 * 1056617079683 := rfl
  have hBridge8 : (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) = N3.frac (1839942256102689936649) (1116439653077831171380489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F01LogY ^ 2) = (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) := pow_two q11EdgeS003G030082F01LogY
  have hBridge10 : (q11EdgeS003G030082F01LogY ^ 2) = N3.frac (1839942256102689936649) (1116439653077831171380489) := hBridge9.trans hBridge8
  have hInt11 : (1391572248927179542400742389384130292061622441715163607704204749587870169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1553606438824997648781167431080756855319687313887596412518315570540797427703362220615177031732641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6228917525189262984333674277120488809543629651091302102384767449 : Int) * (1839942256102689936649 : Int) * (1553606438824997648781167431080756855319687313887596412518315570540797427703362220615177031732641 : Int) = (11460848564374316508425724583810467055049364136649372007711455786757237225160407338401 : Int) * 1391572248927179542400742389384130292061622441715163607704204749587870169 * 1116439653077831171380489 := rfl
  have hBridge15 : (q11EdgeS003G030082F01LogP3 * (q11EdgeS003G030082F01LogY ^ 2)) = N3.frac (11460848564374316508425724583810467055049364136649372007711455786757237225160407338401) (1553606438824997648781167431080756855319687313887596412518315570540797427703362220615177031732641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1553606438824997648781167431080756855319687313887596412518315570540797427703362220615177031732641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1553606438824997648781167431080756855319687313887596412518315570540797427703362220615177031732641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11460848564374316508425724583810467055049364136649372007711455786757237225160407338401 : Int) * 1553606438824997648781167431080756855319687313887596412518315570540797427703362220615177031732641 = (11460848564374316508425724583810467055049364136649372007711455786757237225160407338401 : Int) * 1553606438824997648781167431080756855319687313887596412518315570540797427703362220615177031732641 := rfl
  have hBridge19 : (q11EdgeS003G030082F01LogP3 * (q11EdgeS003G030082F01LogY ^ 2)) = q11EdgeS003G030082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F01LogY ^ 2) 3 q11EdgeS003G030082F01LogP3 q11EdgeS003G030082F01LogP4 q11EdgeS003G030082F01LogP3_exact hBridge19
theorem q11EdgeS003G030082F01LogP5_exact : (q11EdgeS003G030082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G030082F01LogP5 := by
  have hBridge1 : q11EdgeS003G030082F01LogP5 = N3.frac (21087299564386154957990251859743804361914621993858258611612121947927889318602484983890478151099433394958249) (1734507833581265111729082031069671112825657625085465157913441789254542133733839044708355686578223863525276701579531841449) := rfl
  have hBridge2 : q11EdgeS003G030082F01LogP4 = N3.frac (11460848564374316508425724583810467055049364136649372007711455786757237225160407338401) (1553606438824997648781167431080756855319687313887596412518315570540797427703362220615177031732641) := rfl
  have hBridge3 : q11EdgeS003G030082F01LogY = N3.frac (-42894548093) (1056617079683) := rfl
  have hInt4 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42894548093 : Int) * (-42894548093 : Int) * (1116439653077831171380489 : Int) = (1839942256102689936649 : Int) * 1056617079683 * 1056617079683 := rfl
  have hBridge8 : (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) = N3.frac (1839942256102689936649) (1116439653077831171380489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F01LogY ^ 2) = (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) := pow_two q11EdgeS003G030082F01LogY
  have hBridge10 : (q11EdgeS003G030082F01LogY ^ 2) = N3.frac (1839942256102689936649) (1116439653077831171380489) := hBridge9.trans hBridge8
  have hInt11 : (1553606438824997648781167431080756855319687313887596412518315570540797427703362220615177031732641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1734507833581265111729082031069671112825657625085465157913441789254542133733839044708355686578223863525276701579531841449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11460848564374316508425724583810467055049364136649372007711455786757237225160407338401 : Int) * (1839942256102689936649 : Int) * (1734507833581265111729082031069671112825657625085465157913441789254542133733839044708355686578223863525276701579531841449 : Int) = (21087299564386154957990251859743804361914621993858258611612121947927889318602484983890478151099433394958249 : Int) * 1553606438824997648781167431080756855319687313887596412518315570540797427703362220615177031732641 * 1116439653077831171380489 := rfl
  have hBridge15 : (q11EdgeS003G030082F01LogP4 * (q11EdgeS003G030082F01LogY ^ 2)) = N3.frac (21087299564386154957990251859743804361914621993858258611612121947927889318602484983890478151099433394958249) (1734507833581265111729082031069671112825657625085465157913441789254542133733839044708355686578223863525276701579531841449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1734507833581265111729082031069671112825657625085465157913441789254542133733839044708355686578223863525276701579531841449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1734507833581265111729082031069671112825657625085465157913441789254542133733839044708355686578223863525276701579531841449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21087299564386154957990251859743804361914621993858258611612121947927889318602484983890478151099433394958249 : Int) * 1734507833581265111729082031069671112825657625085465157913441789254542133733839044708355686578223863525276701579531841449 = (21087299564386154957990251859743804361914621993858258611612121947927889318602484983890478151099433394958249 : Int) * 1734507833581265111729082031069671112825657625085465157913441789254542133733839044708355686578223863525276701579531841449 := rfl
  have hBridge19 : (q11EdgeS003G030082F01LogP4 * (q11EdgeS003G030082F01LogY ^ 2)) = q11EdgeS003G030082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F01LogY ^ 2) 4 q11EdgeS003G030082F01LogP4 q11EdgeS003G030082F01LogP5 q11EdgeS003G030082F01LogP4_exact hBridge19
theorem q11EdgeS003G030082F01LogP6_exact : (q11EdgeS003G030082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G030082F01LogP6 := by
  have hBridge1 : q11EdgeS003G030082F01LogP6 = N3.frac (38799413535609932664935468782033927199520475774062044894977122097729462696780936419413142986462287347931939155897801585809967601) (1936473323984248145096086711174781106357098626662982960097875527662286792027030641721062886021396368403408970669215374361594096956056497600088561) := rfl
  have hBridge2 : q11EdgeS003G030082F01LogP5 = N3.frac (21087299564386154957990251859743804361914621993858258611612121947927889318602484983890478151099433394958249) (1734507833581265111729082031069671112825657625085465157913441789254542133733839044708355686578223863525276701579531841449) := rfl
  have hBridge3 : q11EdgeS003G030082F01LogY = N3.frac (-42894548093) (1056617079683) := rfl
  have hInt4 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42894548093 : Int) * (-42894548093 : Int) * (1116439653077831171380489 : Int) = (1839942256102689936649 : Int) * 1056617079683 * 1056617079683 := rfl
  have hBridge8 : (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) = N3.frac (1839942256102689936649) (1116439653077831171380489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F01LogY ^ 2) = (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) := pow_two q11EdgeS003G030082F01LogY
  have hBridge10 : (q11EdgeS003G030082F01LogY ^ 2) = N3.frac (1839942256102689936649) (1116439653077831171380489) := hBridge9.trans hBridge8
  have hInt11 : (1734507833581265111729082031069671112825657625085465157913441789254542133733839044708355686578223863525276701579531841449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1936473323984248145096086711174781106357098626662982960097875527662286792027030641721062886021396368403408970669215374361594096956056497600088561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21087299564386154957990251859743804361914621993858258611612121947927889318602484983890478151099433394958249 : Int) * (1839942256102689936649 : Int) * (1936473323984248145096086711174781106357098626662982960097875527662286792027030641721062886021396368403408970669215374361594096956056497600088561 : Int) = (38799413535609932664935468782033927199520475774062044894977122097729462696780936419413142986462287347931939155897801585809967601 : Int) * 1734507833581265111729082031069671112825657625085465157913441789254542133733839044708355686578223863525276701579531841449 * 1116439653077831171380489 := rfl
  have hBridge15 : (q11EdgeS003G030082F01LogP5 * (q11EdgeS003G030082F01LogY ^ 2)) = N3.frac (38799413535609932664935468782033927199520475774062044894977122097729462696780936419413142986462287347931939155897801585809967601) (1936473323984248145096086711174781106357098626662982960097875527662286792027030641721062886021396368403408970669215374361594096956056497600088561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1936473323984248145096086711174781106357098626662982960097875527662286792027030641721062886021396368403408970669215374361594096956056497600088561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1936473323984248145096086711174781106357098626662982960097875527662286792027030641721062886021396368403408970669215374361594096956056497600088561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38799413535609932664935468782033927199520475774062044894977122097729462696780936419413142986462287347931939155897801585809967601 : Int) * 1936473323984248145096086711174781106357098626662982960097875527662286792027030641721062886021396368403408970669215374361594096956056497600088561 = (38799413535609932664935468782033927199520475774062044894977122097729462696780936419413142986462287347931939155897801585809967601 : Int) * 1936473323984248145096086711174781106357098626662982960097875527662286792027030641721062886021396368403408970669215374361594096956056497600088561 := rfl
  have hBridge19 : (q11EdgeS003G030082F01LogP5 * (q11EdgeS003G030082F01LogY ^ 2)) = q11EdgeS003G030082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F01LogY ^ 2) 5 q11EdgeS003G030082F01LogP5 q11EdgeS003G030082F01LogP6 q11EdgeS003G030082F01LogP5_exact hBridge19
def q11EdgeS003G030082F01LogPositive : QI := ⟨((2959172649123 : Rat) / 1099511627776), ((2959172649125 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G030082F01LogPositive_exact : logPos q11EdgeS003G030082F01LogArgument q11EdgeS003G030082F01LogK = q11EdgeS003G030082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G030082F01LogArgument q11EdgeS003G030082F01LogK q11EdgeS003G030082F01LogDown q11EdgeS003G030082F01LogUp q11EdgeS003G030082F01LogY q11EdgeS003G030082F01LogH0 q11EdgeS003G030082F01LogP6 q11EdgeS003G030082F01LogPositive
    q11EdgeS003G030082F01LogDown_exact q11EdgeS003G030082F01LogUp_exact q11EdgeS003G030082F01LogY_exact q11EdgeS003G030082F01LogH0_exact q11EdgeS003G030082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F01LogDown = N3.frac (506861265795) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G030082F01LogUp = N3.frac (1013722531591) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G030082F01LogY = N3.frac (-42894548093) (1056617079683) := rfl
  have hBridge7 : q11EdgeS003G030082F01LogH0 = N3.frac (6013374532725259353134396220488611780018108117732177127181256911006784639890524906515802748517955387240782269561848026930252) (6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785) := rfl
  have hBridge8 : q11EdgeS003G030082F01LogP6 = N3.frac (38799413535609932664935468782033927199520475774062044894977122097729462696780936419413142986462287347931939155897801585809967601) (1936473323984248145096086711174781106357098626662982960097875527662286792027030641721062886021396368403408970669215374361594096956056497600088561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (506861265795 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 506861265794 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G030082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1056617079683 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1056617079682 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-42894548093 : Int) * 1 < (0 : Int) * 1056617079683 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42894548092 rfl
  have hBridge16 : q11EdgeS003G030082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G030082F01LogY) = N3.frac (42894548093) (1056617079683) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-42894548093) (1056617079683))
  have hInt18 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6350342235257524240791730944337560058069810190646705982808970398150546033750830779928804725834613154850179455225480700604802761701011155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-42894548093 : Int) * (6013374532725259353134396220488611780018108117732177127181256911006784639890524906515802748517955387240782269561848026930252 : Int) * (6350342235257524240791730944337560058069810190646705982808970398150546033750830779928804725834613154850179455225480700604802761701011155 : Int) = (-257940983095205039678921428972266189956793075066936577875471002097369144785077806857556430060805021832028173632662380229116853570609436 : Int) * 1056617079683 * 6010069643359083612141269237656410405940903670921136772170075799766988493387752289914452453993545687115083770973077830620785 := rfl
  have hBridge22 : (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogH0) = N3.frac (-257940983095205039678921428972266189956793075066936577875471002097369144785077806857556430060805021832028173632662380229116853570609436) (6350342235257524240791730944337560058069810190646705982808970398150546033750830779928804725834613154850179455225480700604802761701011155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6350342235257524240791730944337560058069810190646705982808970398150546033750830779928804725834613154850179455225480700604802761701011155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6350342235257524240791730944337560058069810190646705982808970398150546033750830779928804725834613154850179455225480700604802761701011155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-257940983095205039678921428972266189956793075066936577875471002097369144785077806857556430060805021832028173632662380229116853570609436 : Int) * (6350342235257524240791730944337560058069810190646705982808970398150546033750830779928804725834613154850179455225480700604802761701011155 : Int) = (-515881966190410079357842857944532379913586150133873155750942004194738289570155613715112860121610043664056347265324760458233707141218872 : Int) * 1 * 6350342235257524240791730944337560058069810190646705982808970398150546033750830779928804725834613154850179455225480700604802761701011155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogH0)) = N3.frac (-515881966190410079357842857944532379913586150133873155750942004194738289570155613715112860121610043664056347265324760458233707141218872) (6350342235257524240791730944337560058069810190646705982808970398150546033750830779928804725834613154850179455225480700604802761701011155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1936473323984248145096086711174781106357098626662982960097875527662286792027030641721062886021396368403408970669215374361594096956056497600088561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2046110788472268197363836798192841094795801377461450934736208155890958154045223484653266927698723713436231599850431351046913145198319976074162673325993806163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42894548093 : Int) * (38799413535609932664935468782033927199520475774062044894977122097729462696780936419413142986462287347931939155897801585809967601 : Int) * (2046110788472268197363836798192841094795801377461450934736208155890958154045223484653266927698723713436231599850431351046913145198319976074162673325993806163 : Int) = (1664283309883415424784566120412454424617491854628745786713521297955789483750119353528092280669092232576651988213408074715497321619866334893 : Int) * 1056617079683 * 1936473323984248145096086711174781106357098626662982960097875527662286792027030641721062886021396368403408970669215374361594096956056497600088561 := rfl
  have hBridge32 : ((-q11EdgeS003G030082F01LogY) * q11EdgeS003G030082F01LogP6) = N3.frac (1664283309883415424784566120412454424617491854628745786713521297955789483750119353528092280669092232576651988213408074715497321619866334893) (2046110788472268197363836798192841094795801377461450934736208155890958154045223484653266927698723713436231599850431351046913145198319976074162673325993806163) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1056617079683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-42894548093 : Int) * (-42894548093 : Int) * (1116439653077831171380489 : Int) = (1839942256102689936649 : Int) * 1056617079683 * 1056617079683 := rfl
  have hBridge37 : (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) = N3.frac (1839942256102689936649) (1116439653077831171380489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G030082F01LogY ^ 2) = (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogY) := pow_two q11EdgeS003G030082F01LogY
  have hBridge39 : (q11EdgeS003G030082F01LogY ^ 2) = N3.frac (1839942256102689936649) (1116439653077831171380489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1116439653077831171380489 - (1839942256102689936649 : Int) * 1) * (1116439653077831171380489 : Int) = (1114599710821728481443840 : Int) * 1 * 1116439653077831171380489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G030082F01LogY ^ 2)) = N3.frac (1114599710821728481443840) (1116439653077831171380489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2046110788472268197363836798192841094795801377461450934736208155890958154045223484653266927698723713436231599850431351046913145198319976074162673325993806163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1116439653077831171380489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2042738706792798088234135473841222928749320126507539040977283134516895955964350078706350022788109685202739950566917524523306031979573982367497137176214241280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1114599710821728481443840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1664283309883415424784566120412454424617491854628745786713521297955789483750119353528092280669092232576651988213408074715497321619866334893 : Int) * 1116439653077831171380489 * (2042738706792798088234135473841222928749320126507539040977283134516895955964350078706350022788109685202739950566917524523306031979573982367497137176214241280 : Int) = (1664283309883415424784566120412454424617491854628745786713521297955789483750119353528092280669092232576651988213408074715497321619866334893 : Int) * 2046110788472268197363836798192841094795801377461450934736208155890958154045223484653266927698723713436231599850431351046913145198319976074162673325993806163 * (1114599710821728481443840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G030082F01LogY) * q11EdgeS003G030082F01LogP6) / ((1 : Rat) - (q11EdgeS003G030082F01LogY ^ 2))) = N3.frac (1664283309883415424784566120412454424617491854628745786713521297955789483750119353528092280669092232576651988213408074715497321619866334893) (2042738706792798088234135473841222928749320126507539040977283134516895955964350078706350022788109685202739950566917524523306031979573982367497137176214241280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2042738706792798088234135473841222928749320126507539040977283134516895955964350078706350022788109685202739950566917524523306031979573982367497137176214241280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1021369353396399044117067736920611464374660063253769520488641567258447977982175039353175011394054842601369975283458762261653015989786991183748568588107120640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1664283309883415424784566120412454424617491854628745786713521297955789483750119353528092280669092232576651988213408074715497321619866334893 : Int) * (1021369353396399044117067736920611464374660063253769520488641567258447977982175039353175011394054842601369975283458762261653015989786991183748568588107120640 : Int) = (1664283309883415424784566120412454424617491854628745786713521297955789483750119353528092280669092232576651988213408074715497321619866334893 : Int) * 1 * 2042738706792798088234135473841222928749320126507539040977283134516895955964350078706350022788109685202739950566917524523306031979573982367497137176214241280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G030082F01LogY) * q11EdgeS003G030082F01LogP6) / ((1 : Rat) - (q11EdgeS003G030082F01LogY ^ 2)))) = N3.frac (1664283309883415424784566120412454424617491854628745786713521297955789483750119353528092280669092232576651988213408074715497321619866334893) (1021369353396399044117067736920611464374660063253769520488641567258447977982175039353175011394054842601369975283458762261653015989786991183748568588107120640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G030082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G030082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G030082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G030082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1013722531591 : Int) * 549755813888 - (506861265795 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G030082F01LogUp - q11EdgeS003G030082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1013722531590 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (506861265795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1013722531590 : Int) = (1 : Int) * 1099511627776 * (506861265795 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G030082F01LogUp - q11EdgeS003G030082F01LogDown) / q11EdgeS003G030082F01LogDown) = N3.frac (1) (1013722531590) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6350342235257524240791730944337560058069810190646705982808970398150546033750830779928804725834613154850179455225480700604802761701011155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1021369353396399044117067736920611464374660063253769520488641567258447977982175039353175011394054842601369975283458762261653015989786991183748568588107120640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-515881966190410079357842857944532379913586150133873155750942004194738289570155613715112860121610043664056347265324760458233707141218872 : Int) * 1021369353396399044117067736920611464374660063253769520488641567258447977982175039353175011394054842601369975283458762261653015989786991183748568588107120640 - (1664283309883415424784566120412454424617491854628745786713521297955789483750119353528092280669092232576651988213408074715497321619866334893 : Int) * 6350342235257524240791730944337560058069810190646705982808970398150546033750830779928804725834613154850179455225480700604802761701011155) * (235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840 : Int) = (-19166729677799193181624001877812571907066017044311598436299831815893287729334336285272423224390152141111194513772784704512120798800681045001954786010857231899 : Int) * 6350342235257524240791730944337560058069810190646705982808970398150546033750830779928804725834613154850179455225480700604802761701011155 * 1021369353396399044117067736920611464374660063253769520488641567258447977982175039353175011394054842601369975283458762261653015989786991183748568588107120640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082F01LogY) * q11EdgeS003G030082F01LogP6) / ((1 : Rat) - (q11EdgeS003G030082F01LogY ^ 2))))) = N3.frac (-19166729677799193181624001877812571907066017044311598436299831815893287729334336285272423224390152141111194513772784704512120798800681045001954786010857231899) (235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G030082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (22500640929657762450317635271898388697676322423135829852378483012838505069149249466951697123720805038539549283073327453846153897632674690575210508713984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-19166729677799193181624001877812571907066017044311598436299831815893287729334336285272423224390152141111194513772784704512120798800681045001954786010857231899 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840) * (22500640929657762450317635271898388697676322423135829852378483012838505069149249466951697123720805038539549283073327453846153897632674690575210508713984000000000000000000000 : Int) = (60557141502414086032498051681571537893119110827803507513707987102275807174506693042900962804179638446592514725115473183437921089063604055175715149405230195605342686884852437 : Int) * 235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082F01LogY) * q11EdgeS003G030082F01LogP6) / ((1 : Rat) - (q11EdgeS003G030082F01LogY ^ 2))))) + ((q11EdgeS003G030082F01LogK : Rat) * L2.lo)) = N3.frac (60557141502414086032498051681571537893119110827803507513707987102275807174506693042900962804179638446592514725115473183437921089063604055175715149405230195605342686884852437) (22500640929657762450317635271898388697676322423135829852378483012838505069149249466951697123720805038539549283073327453846153897632674690575210508713984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6350342235257524240791730944337560058069810190646705982808970398150546033750830779928804725834613154850179455225480700604802761701011155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1021369353396399044117067736920611464374660063253769520488641567258447977982175039353175011394054842601369975283458762261653015989786991183748568588107120640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-515881966190410079357842857944532379913586150133873155750942004194738289570155613715112860121610043664056347265324760458233707141218872 : Int) * 1021369353396399044117067736920611464374660063253769520488641567258447977982175039353175011394054842601369975283458762261653015989786991183748568588107120640 + (1664283309883415424784566120412454424617491854628745786713521297955789483750119353528092280669092232576651988213408074715497321619866334893 : Int) * 6350342235257524240791730944337560058069810190646705982808970398150546033750830779928804725834613154850179455225480700604802761701011155) * (235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840 : Int) = (-19166729677799192412725112711674645656596469413757654263018594977412734267687496629697681731835010811132560844652173254098902244206150526442192197632610511333 : Int) * 6350342235257524240791730944337560058069810190646705982808970398150546033750830779928804725834613154850179455225480700604802761701011155 * 1021369353396399044117067736920611464374660063253769520488641567258447977982175039353175011394054842601369975283458762261653015989786991183748568588107120640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082F01LogY) * q11EdgeS003G030082F01LogP6) / ((1 : Rat) - (q11EdgeS003G030082F01LogY ^ 2))))) = N3.frac (-19166729677799192412725112711674645656596469413757654263018594977412734267687496629697681731835010811132560844652173254098902244206150526442192197632610511333) (235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1013722531590 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-19166729677799192412725112711674645656596469413757654263018594977412734267687496629697681731835010811132560844652173254098902244206150526442192197632610511333 : Int) * 1013722531590 + (1 : Int) * 235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840) * (235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840 : Int) = (-19166729677566449908457689951123155834276162070108837660106551224569708637176659773381928512313949354016145614317087135358212871065015206702148897443971049957 : Int) * 235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840 * 1013722531590 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082F01LogY) * q11EdgeS003G030082F01LogP6) / ((1 : Rat) - (q11EdgeS003G030082F01LogY ^ 2))))) + ((q11EdgeS003G030082F01LogUp - q11EdgeS003G030082F01LogDown) / q11EdgeS003G030082F01LogDown)) = N3.frac (-19166729677566449908457689951123155834276162070108837660106551224569708637176659773381928512313949354016145614317087135358212871065015206702148897443971049957) (235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G030082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (22500640929657762450317635271898388697676322423135829852378483012838505069149249466951697123720805038539549283073327453846153897632674690575210508713984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19166729677566449908457689951123155834276162070108837660106551224569708637176659773381928512313949354016145614317087135358212871065015206702148897443971049957 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840) * (22500640929657762450317635271898388697676322423135829852378483012838505069149249466951697123720805038539549283073327453846153897632674690575210508713984000000000000000000000 : Int) = (60557141502436282160781557808855367466707866012274390479680455143673861500477264686733865773895875755424433690453589280289038584113803729269874588047870248572012120228302123 : Int) * 235936320634568179191042647228661248270546474611620759232876202036701482913882434090583427632026668640916464290478974082441846693640794963445919343852744867840 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082F01LogY) * q11EdgeS003G030082F01LogP6) / ((1 : Rat) - (q11EdgeS003G030082F01LogY ^ 2))))) + ((q11EdgeS003G030082F01LogUp - q11EdgeS003G030082F01LogDown) / q11EdgeS003G030082F01LogDown)) + ((q11EdgeS003G030082F01LogK : Rat) * L2.hi)) = N3.frac (60557141502436282160781557808855367466707866012274390479680455143673861500477264686733865773895875755424433690453589280289038584113803729269874588047870248572012120228302123) (22500640929657762450317635271898388697676322423135829852378483012838505069149249466951697123720805038539549283073327453846153897632674690575210508713984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (22500640929657762450317635271898388697676322423135829852378483012838505069149249466951697123720805038539549283073327453846153897632674690575210508713984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2959172649123 : Int) * 22500640929657762450317635271898388697676322423135829852378483012838505069149249466951697123720805038539549283073327453846153897632674690575210508713984000000000000000000000 ≤ (60557141502414086032498051681571537893119110827803507513707987102275807174506693042900962804179638446592514725115473183437921089063604055175715149405230195605342686884852437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115559316165999604836370877054076868841215957493932810312675292704512420162996899549676202803742990449284825937515939328243829885079882899181422581187339061589683430490112 rfl
  have hInt115 : (60557141502414086032498051681571537893119110827803507513707987102275807174506693042900962804179638446592514725115473183437921089063604055175715149405230195605342686884852437 : Int) * 1099511627776 < ((2959172649123 : Int)+1) * 22500640929657762450317635271898388697676322423135829852378483012838505069149249466951697123720805038539549283073327453846153897632674690575210508713984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22385081613491762845481264394844311828835106465641897042065807720133992648986252567402020920917062048090264457135811514517910067747594807676029086132796660938410316569509887 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082F01LogY) * q11EdgeS003G030082F01LogP6) / ((1 : Rat) - (q11EdgeS003G030082F01LogY ^ 2))))) + ((q11EdgeS003G030082F01LogK : Rat) * L2.lo))) = N3.frac (2959172649123) 1099511627776 := root129_rdn_cert (2959172649123 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (22500640929657762450317635271898388697676322423135829852378483012838505069149249466951697123720805038539549283073327453846153897632674690575210508713984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2959172649125 : Int)-1) * 22500640929657762450317635271898388697676322423135829852378483012838505069149249466951697123720805038539549283073327453846153897632674690575210508713984000000000000000000000 < (60557141502436282160781557808855367466707866012274390479680455143673861500477264686733865773895875755424433690453589280289038584113803729269874588047870248572012120228302123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2019819525830971976832035624695879058304580726737257955647458987047746534957003412762495330767780716547487408904053392758756429346347868767531513304769867821484004446568447 rfl
  have hInt119 : (60557141502436282160781557808855367466707866012274390479680455143673861500477264686733865773895875755424433690453589280289038584113803729269874588047870248572012120228302123 : Int) * 1099511627776 ≤ (2959172649125 : Int) * 22500640929657762450317635271898388697676322423135829852378483012838505069149249466951697123720805038539549283073327453846153897632674690575210508713984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20480821403826790473485599647202509639371741696398571896731024025790758534192246054189201792953024321992061874169274061087397468286326821807678995409214132178515995553431552 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082F01LogY) * q11EdgeS003G030082F01LogP6) / ((1 : Rat) - (q11EdgeS003G030082F01LogY ^ 2))))) + ((q11EdgeS003G030082F01LogUp - q11EdgeS003G030082F01LogDown) / q11EdgeS003G030082F01LogDown)) + ((q11EdgeS003G030082F01LogK : Rat) * L2.hi))) = N3.frac (2959172649125) 1099511627776 := root129_rup_cert (2959172649125 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G030082F01LogPositive.lo = N3.frac (2959172649123) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G030082F01LogPositive.hi = N3.frac (2959172649125) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2959172649123 : Int) * 1099511627776 = (2959172649123 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082F01LogY) * q11EdgeS003G030082F01LogP6) / ((1 : Rat) - (q11EdgeS003G030082F01LogY ^ 2))))) + ((q11EdgeS003G030082F01LogK : Rat) * L2.lo))) = q11EdgeS003G030082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2959172649125 : Int) * 1099511627776 = (2959172649125 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G030082F01LogY * q11EdgeS003G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082F01LogY) * q11EdgeS003G030082F01LogP6) / ((1 : Rat) - (q11EdgeS003G030082F01LogY ^ 2))))) + ((q11EdgeS003G030082F01LogUp - q11EdgeS003G030082F01LogDown) / q11EdgeS003G030082F01LogDown)) + ((q11EdgeS003G030082F01LogK : Rat) * L2.hi))) = q11EdgeS003G030082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G030082F01LogValue : QI := ⟨((2959172649123 : Rat) / 1099511627776), ((2959172649125 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G030082F01LogValue_exact : logI q11EdgeS003G030082F01LogArgument = q11EdgeS003G030082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G030082F01LogArgument q11EdgeS003G030082F01LogK q11EdgeS003G030082F01LogPositive q11EdgeS003G030082F01LogValue q11EdgeS003G030082F01LogK_exact q11EdgeS003G030082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F01LogArgument = N3.frac (1474143153116922435509610940399290361) (99931039272867182911115034025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99931039272867182911115034025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99931039272867182911115034024999999 rfl
  have hInt7 : (0 : Int) * 99931039272867182911115034025000000 < (1474143153116922435509610940399290361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1474143153116922435509610940399290360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G030082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082F01LogPositive.lo = N3.frac (2959172649123) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G030082F01LogPositive.hi = N3.frac (2959172649125) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G030082F01LogValue.lo = N3.frac (2959172649123) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G030082F01LogValue.hi = N3.frac (2959172649125) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2959172649123 : Int) * 1099511627776 = (2959172649123 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G030082F01LogPositive.lo = q11EdgeS003G030082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2959172649125 : Int) * 1099511627776 = (2959172649125 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G030082F01LogPositive.hi = q11EdgeS003G030082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G030082F01AtanMagnitude : Rat := ((1206909438085544981 : Rat) / 132335790234375000)
def q11EdgeS003G030082F01AtanReduced : Rat := ((132335790234375000 : Rat) / 1206909438085544981)
def q11EdgeS003G030082F01AtanRatio : Rat := ((132335790234375000 : Rat) / 1206909438085544981)
def q11EdgeS003G030082F01AtanDown : Rat := ((60279891573 : Rat) / 549755813888)
def q11EdgeS003G030082F01AtanUp : Rat := ((120559783147 : Rat) / 1099511627776)
def q11EdgeS003G030082F01AtanIndex : Nat := 0
theorem q11EdgeS003G030082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G030082F01AtanArgument = q11EdgeS003G030082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G030082F01AtanArgument = N3.frac (1206909438085544981) (132335790234375000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt5 : (0 : Int) * 132335790234375000 ≤ (1206909438085544981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206909438085544981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G030082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G030082F01AtanMagnitude = N3.frac (1206909438085544981) (132335790234375000) := rfl
  have hInt8 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1206909438085544981 : Int) * 132335790234375000 = (1206909438085544981 : Int) * 132335790234375000 := rfl
  have hBridge11 : q11EdgeS003G030082F01AtanArgument = q11EdgeS003G030082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G030082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G030082F01AtanMagnitude = q11EdgeS003G030082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G030082F01AtanMagnitude = N3.frac (1206909438085544981) (132335790234375000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt5 : (1 : Int) * 132335790234375000 < (1206909438085544981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074573647851169980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G030082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1206909438085544981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1206909438085544981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 132335790234375000 * (1206909438085544981 : Int) = (132335790234375000 : Int) * 1 * (1206909438085544981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G030082F01AtanMagnitude) = N3.frac (132335790234375000) (1206909438085544981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G030082F01AtanReduced = N3.frac (132335790234375000) (1206909438085544981) := rfl
  have hInt14 : (1206909438085544981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1206909438085544981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (132335790234375000 : Int) * 1206909438085544981 = (132335790234375000 : Int) * 1206909438085544981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G030082F01AtanMagnitude) = q11EdgeS003G030082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G030082F01AtanIndex_exact : atIdx q11EdgeS003G030082F01AtanReduced = q11EdgeS003G030082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G030082F01AtanReduced = N3.frac (132335790234375000) (1206909438085544981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1206909438085544981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1206909438085544980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (132335790234375000 : Int) * 8 < (1 : Int) * 1206909438085544981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148223116210544980 rfl
  have hBridge13 : q11EdgeS003G030082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G030082F01AtanIndex]
theorem q11EdgeS003G030082F01AtanRatio_exact : (q11EdgeS003G030082F01AtanReduced - (q11EdgeS003G030082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G030082F01AtanReduced * ((q11EdgeS003G030082F01AtanIndex : Rat) / 4)) = q11EdgeS003G030082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G030082F01AtanReduced = N3.frac (132335790234375000) (1206909438085544981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G030082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G030082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G030082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G030082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1206909438085544981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1206909438085544981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((132335790234375000 : Int) * 1 - (0 : Int) * 1206909438085544981) * (1206909438085544981 : Int) = (132335790234375000 : Int) * 1206909438085544981 * 1 := rfl
  have hBridge16 : (q11EdgeS003G030082F01AtanReduced - ((q11EdgeS003G030082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (132335790234375000) (1206909438085544981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1206909438085544981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132335790234375000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1206909438085544981 * 1 := rfl
  have hBridge22 : (q11EdgeS003G030082F01AtanReduced * ((q11EdgeS003G030082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G030082F01AtanReduced * ((q11EdgeS003G030082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1206909438085544981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1206909438085544981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (132335790234375000 : Int) * 1 * (1206909438085544981 : Int) = (132335790234375000 : Int) * 1206909438085544981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082F01AtanReduced - ((q11EdgeS003G030082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082F01AtanReduced * ((q11EdgeS003G030082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (132335790234375000) (1206909438085544981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G030082F01AtanRatio = N3.frac (132335790234375000) (1206909438085544981) := rfl
  have hInt35 : (1206909438085544981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1206909438085544981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (132335790234375000 : Int) * 1206909438085544981 = (132335790234375000 : Int) * 1206909438085544981 := rfl
  have hBridge38 : ((q11EdgeS003G030082F01AtanReduced - ((q11EdgeS003G030082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082F01AtanReduced * ((q11EdgeS003G030082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G030082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G030082F01AtanDown_exact : rdn q11EdgeS003G030082F01AtanRatio = q11EdgeS003G030082F01AtanDown := by
  have hBridge1 : q11EdgeS003G030082F01AtanRatio = N3.frac (132335790234375000) (1206909438085544981) := rfl
  have hInt2 : 0 < (1206909438085544981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (120559783146 : Int) * 1206909438085544981 ≤ (132335790234375000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1166924493411309774 rfl
  have hInt4 : (132335790234375000 : Int) * 1099511627776 < ((120559783146 : Int)+1) * 1206909438085544981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39984944674235206 rfl
  have hBridge5 : (rdn q11EdgeS003G030082F01AtanRatio) = N3.frac (120559783146) 1099511627776 := root129_rdn_cert (120559783146 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082F01AtanDown = N3.frac (60279891573) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120559783146 : Int) * 549755813888 = (60279891573 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G030082F01AtanRatio) = q11EdgeS003G030082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G030082F01AtanUp_exact : rup q11EdgeS003G030082F01AtanRatio = q11EdgeS003G030082F01AtanUp := by
  have hBridge1 : q11EdgeS003G030082F01AtanRatio = N3.frac (132335790234375000) (1206909438085544981) := rfl
  have hInt2 : 0 < (1206909438085544981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((120559783147 : Int)-1) * 1206909438085544981 < (132335790234375000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1166924493411309773 rfl
  have hInt4 : (132335790234375000 : Int) * 1099511627776 ≤ (120559783147 : Int) * 1206909438085544981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39984944674235207 rfl
  have hBridge5 : (rup q11EdgeS003G030082F01AtanRatio) = N3.frac (120559783147) 1099511627776 := root129_rup_cert (120559783147 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082F01AtanUp = N3.frac (120559783147) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120559783147 : Int) * 1099511627776 = (120559783147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G030082F01AtanRatio) = q11EdgeS003G030082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G030082F01AtanH0 : Rat := ((87909311274639827210578988316941982607911991221363054891267731360467250757945934893234940868338136444621187823813760543 : Rat) / (35 * 2 ^ 390))
def q11EdgeS003G030082F01AtanH1 : Rat := ((289940795515155167568742299356927238495942976137745914483347774343687585529367247550044385533179 : Rat) / (105 * 2 ^ 312))
def q11EdgeS003G030082F01AtanH2 : Rat := ((191604698799281899245760494619415780019708531772961720380784873201386063 : Rat) / (35 * 2 ^ 234))
def q11EdgeS003G030082F01AtanH3 : Rat := ((90498092829867204922829566257682420295783816805 : Rat) / (7 * 2 ^ 156))
def q11EdgeS003G030082F01AtanH4 : Rat := ((299258455998886954792093 : Rat) / (9 * 2 ^ 78))
def q11EdgeS003G030082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082F01AtanP1 : Rat := ((3633665328052636414329 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G030082F01AtanP2 : Rat := ((13203523716291873811477829961937414156520241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G030082F01AtanP3 : Rat := ((47977186336010476741851716090808273020198312883013517462150933289 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G030082F01AtanP4 : Rat := ((174333038526681974239938872143138646071887913654294049140197476606325756892133842698081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G030082F01AtanP5 : Rat := ((633467917628468758725378984663657078662041709316998045219818579858039528879834627509541786140747102769202649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G030082F01AtanP6 : Rat := ((2301810408720270394088028014902275850580335179535859330335719800791030846795729906998995914173417298205147526288019965893728357521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G030082F01AtanH6_exact : hsum (-q11EdgeS003G030082F01AtanDown ^ 2) 6 0 = q11EdgeS003G030082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G030082F01AtanDown = N3.frac (60279891573) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60279891573 : Int) * (60279891573 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3633665328052636414329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F01AtanDown ^ 2) = (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) := pow_two q11EdgeS003G030082F01AtanDown
  have hBridge8 : (q11EdgeS003G030082F01AtanDown ^ 2) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F01AtanDown ^ 2)) = N3.frac (-3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G030082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G030082F01AtanH5_exact : hsum (-q11EdgeS003G030082F01AtanDown ^ 2) 5 1 = q11EdgeS003G030082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G030082F01AtanDown = N3.frac (60279891573) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60279891573 : Int) * (60279891573 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3633665328052636414329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F01AtanDown ^ 2) = (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) := pow_two q11EdgeS003G030082F01AtanDown
  have hBridge8 : (q11EdgeS003G030082F01AtanDown ^ 2) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F01AtanDown ^ 2)) = N3.frac (-3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3633665328052636414329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH6)) = q11EdgeS003G030082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F01AtanDown ^ 2) 5 0 q11EdgeS003G030082F01AtanH6 q11EdgeS003G030082F01AtanH5 q11EdgeS003G030082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8f49eff68cbdaf7b : q11EdgeS003G030082F01AtanH4 = N3.frac (299258455998886954792093) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G030082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F01AtanH4_exact : hsum (-q11EdgeS003G030082F01AtanDown ^ 2) 4 2 = q11EdgeS003G030082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G030082F01AtanDown = N3.frac (60279891573) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60279891573 : Int) * (60279891573 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3633665328052636414329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F01AtanDown ^ 2) = (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) := pow_two q11EdgeS003G030082F01AtanDown
  have hBridge8 : (q11EdgeS003G030082F01AtanDown ^ 2) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F01AtanDown ^ 2)) = N3.frac (-3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F01AtanH4 = N3.frac (299258455998886954792093) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8f49eff68cbdaf7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3633665328052636414329 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-330333211641148764939 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH5) = N3.frac (-330333211641148764939) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-330333211641148764939 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (299258455998886954792093 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH5)) = N3.frac (299258455998886954792093) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (299258455998886954792093 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (299258455998886954792093 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH5)) = q11EdgeS003G030082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F01AtanDown ^ 2) 4 1 q11EdgeS003G030082F01AtanH5 q11EdgeS003G030082F01AtanH4 q11EdgeS003G030082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_984cfec45840dc94 : q11EdgeS003G030082F01AtanH3 = N3.frac (90498092829867204922829566257682420295783816805) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G030082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F01AtanH3_exact : hsum (-q11EdgeS003G030082F01AtanDown ^ 2) 3 3 = q11EdgeS003G030082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G030082F01AtanDown = N3.frac (60279891573) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60279891573 : Int) * (60279891573 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3633665328052636414329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F01AtanDown ^ 2) = (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) := pow_two q11EdgeS003G030082F01AtanDown
  have hBridge8 : (q11EdgeS003G030082F01AtanDown ^ 2) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F01AtanDown ^ 2)) = N3.frac (-3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F01AtanH3 = N3.frac (90498092829867204922829566257682420295783816805) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_984cfec45840dc94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F01AtanH4 = N3.frac (299258455998886954792093) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8f49eff68cbdaf7b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3633665328052636414329 : Int) * (299258455998886954792093 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-120822786187746780700105112440752633244566733 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH4) = N3.frac (-120822786187746780700105112440752633244566733) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-120822786187746780700105112440752633244566733 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (90498092829867204922829566257682420295783816805 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH4)) = N3.frac (90498092829867204922829566257682420295783816805) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (90498092829867204922829566257682420295783816805 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (90498092829867204922829566257682420295783816805 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH4)) = q11EdgeS003G030082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F01AtanDown ^ 2) 3 2 q11EdgeS003G030082F01AtanH4 q11EdgeS003G030082F01AtanH3 q11EdgeS003G030082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d35c77ceb4d7c5b0 : q11EdgeS003G030082F01AtanH2 = N3.frac (191604698799281899245760494619415780019708531772961720380784873201386063) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G030082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F01AtanH2_exact : hsum (-q11EdgeS003G030082F01AtanDown ^ 2) 2 4 = q11EdgeS003G030082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G030082F01AtanDown = N3.frac (60279891573) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60279891573 : Int) * (60279891573 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3633665328052636414329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F01AtanDown ^ 2) = (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) := pow_two q11EdgeS003G030082F01AtanDown
  have hBridge8 : (q11EdgeS003G030082F01AtanDown ^ 2) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F01AtanDown ^ 2)) = N3.frac (-3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F01AtanH2 = N3.frac (191604698799281899245760494619415780019708531772961720380784873201386063) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d35c77ceb4d7c5b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F01AtanH3 = N3.frac (90498092829867204922829566257682420295783816805) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_984cfec45840dc94
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-3633665328052636414329 : Int) * (90498092829867204922829566257682420295783816805 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-328839782170777360482533904868186529784503889561820632753161012998845 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH3) = N3.frac (-328839782170777360482533904868186529784503889561820632753161012998845) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-328839782170777360482533904868186529784503889561820632753161012998845 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (191604698799281899245760494619415780019708531772961720380784873201386063 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH3)) = N3.frac (191604698799281899245760494619415780019708531772961720380784873201386063) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (191604698799281899245760494619415780019708531772961720380784873201386063 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (191604698799281899245760494619415780019708531772961720380784873201386063 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH3)) = q11EdgeS003G030082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F01AtanDown ^ 2) 2 3 q11EdgeS003G030082F01AtanH3 q11EdgeS003G030082F01AtanH2 q11EdgeS003G030082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4004bc80bed3fae9 : q11EdgeS003G030082F01AtanH1 = N3.frac (289940795515155167568742299356927238495942976137745914483347774343687585529367247550044385533179) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G030082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F01AtanH1_exact : hsum (-q11EdgeS003G030082F01AtanDown ^ 2) 1 5 = q11EdgeS003G030082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G030082F01AtanDown = N3.frac (60279891573) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60279891573 : Int) * (60279891573 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3633665328052636414329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F01AtanDown ^ 2) = (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) := pow_two q11EdgeS003G030082F01AtanDown
  have hBridge8 : (q11EdgeS003G030082F01AtanDown ^ 2) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F01AtanDown ^ 2)) = N3.frac (-3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F01AtanH1 = N3.frac (289940795515155167568742299356927238495942976137745914483347774343687585529367247550044385533179) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4004bc80bed3fae9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F01AtanH2 = N3.frac (191604698799281899245760494619415780019708531772961720380784873201386063) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d35c77ceb4d7c5b0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-3633665328052636414329 : Int) * (191604698799281899245760494619415780019708531772961720380784873201386063 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-696227350718919252900691511147071557465177592734235469283106825252172534901567549469154096727 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH2) = N3.frac (-696227350718919252900691511147071557465177592734235469283106825252172534901567549469154096727) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-696227350718919252900691511147071557465177592734235469283106825252172534901567549469154096727 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (289940795515155167568742299356927238495942976137745914483347774343687585529367247550044385533179 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH2)) = N3.frac (289940795515155167568742299356927238495942976137745914483347774343687585529367247550044385533179) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (289940795515155167568742299356927238495942976137745914483347774343687585529367247550044385533179 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (289940795515155167568742299356927238495942976137745914483347774343687585529367247550044385533179 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH2)) = q11EdgeS003G030082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F01AtanDown ^ 2) 1 4 q11EdgeS003G030082F01AtanH2 q11EdgeS003G030082F01AtanH1 q11EdgeS003G030082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2b753f6b0e62db4a : q11EdgeS003G030082F01AtanH0 = N3.frac (87909311274639827210578988316941982607911991221363054891267731360467250757945934893234940868338136444621187823813760543) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G030082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F01AtanH0_exact : hsum (-q11EdgeS003G030082F01AtanDown ^ 2) 0 6 = q11EdgeS003G030082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G030082F01AtanDown = N3.frac (60279891573) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60279891573 : Int) * (60279891573 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3633665328052636414329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F01AtanDown ^ 2) = (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) := pow_two q11EdgeS003G030082F01AtanDown
  have hBridge8 : (q11EdgeS003G030082F01AtanDown ^ 2) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F01AtanDown ^ 2)) = N3.frac (-3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F01AtanH0 = N3.frac (87909311274639827210578988316941982607911991221363054891267731360467250757945934893234940868338136444621187823813760543) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2b753f6b0e62db4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F01AtanH1 = N3.frac (289940795515155167568742299356927238495942976137745914483347774343687585529367247550044385533179) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4004bc80bed3fae9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-3633665328052636414329 : Int) * (289940795515155167568742299356927238495942976137745914483347774343687585529367247550044385533179 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-351182605283806224926061507379712315466624744479545644936445865043166010207816876333015542604074590785658874473507297 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH1) = N3.frac (-351182605283806224926061507379712315466624744479545644936445865043166010207816876333015542604074590785658874473507297) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-351182605283806224926061507379712315466624744479545644936445865043166010207816876333015542604074590785658874473507297 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (87909311274639827210578988316941982607911991221363054891267731360467250757945934893234940868338136444621187823813760543 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH1)) = N3.frac (87909311274639827210578988316941982607911991221363054891267731360467250757945934893234940868338136444621187823813760543) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (87909311274639827210578988316941982607911991221363054891267731360467250757945934893234940868338136444621187823813760543 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (87909311274639827210578988316941982607911991221363054891267731360467250757945934893234940868338136444621187823813760543 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082F01AtanDown ^ 2)) * q11EdgeS003G030082F01AtanH1)) = q11EdgeS003G030082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F01AtanDown ^ 2) 0 5 q11EdgeS003G030082F01AtanH1 q11EdgeS003G030082F01AtanH0 q11EdgeS003G030082F01AtanH1_exact hBridge33
theorem q11EdgeS003G030082F01AtanP0_exact : (q11EdgeS003G030082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G030082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G030082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6fb2cfb7b66c322e : q11EdgeS003G030082F01AtanP1 = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G030082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F01AtanP1_exact : (q11EdgeS003G030082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G030082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G030082F01AtanP1 = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6fb2cfb7b66c322e
  have hBridge2 : q11EdgeS003G030082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082F01AtanDown = N3.frac (60279891573) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60279891573 : Int) * (60279891573 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3633665328052636414329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F01AtanDown ^ 2) = (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) := pow_two q11EdgeS003G030082F01AtanDown
  have hBridge10 : (q11EdgeS003G030082F01AtanDown ^ 2) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3633665328052636414329 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3633665328052636414329 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F01AtanP0 * (q11EdgeS003G030082F01AtanDown ^ 2)) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3633665328052636414329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3633665328052636414329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F01AtanP0 * (q11EdgeS003G030082F01AtanDown ^ 2)) = q11EdgeS003G030082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F01AtanDown ^ 2) 0 q11EdgeS003G030082F01AtanP0 q11EdgeS003G030082F01AtanP1 q11EdgeS003G030082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ae61c94b70b7980d : q11EdgeS003G030082F01AtanP2 = N3.frac (13203523716291873811477829961937414156520241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G030082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F01AtanP2_exact : (q11EdgeS003G030082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G030082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G030082F01AtanP2 = N3.frac (13203523716291873811477829961937414156520241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ae61c94b70b7980d
  have hBridge2 : q11EdgeS003G030082F01AtanP1 = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6fb2cfb7b66c322e
  have hBridge3 : q11EdgeS003G030082F01AtanDown = N3.frac (60279891573) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60279891573 : Int) * (60279891573 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3633665328052636414329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F01AtanDown ^ 2) = (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) := pow_two q11EdgeS003G030082F01AtanDown
  have hBridge10 : (q11EdgeS003G030082F01AtanDown ^ 2) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3633665328052636414329 : Int) * (3633665328052636414329 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (13203523716291873811477829961937414156520241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F01AtanP1 * (q11EdgeS003G030082F01AtanDown ^ 2)) = N3.frac (13203523716291873811477829961937414156520241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13203523716291873811477829961937414156520241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (13203523716291873811477829961937414156520241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F01AtanP1 * (q11EdgeS003G030082F01AtanDown ^ 2)) = q11EdgeS003G030082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F01AtanDown ^ 2) 1 q11EdgeS003G030082F01AtanP1 q11EdgeS003G030082F01AtanP2 q11EdgeS003G030082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8773662026903126 : q11EdgeS003G030082F01AtanP3 = N3.frac (47977186336010476741851716090808273020198312883013517462150933289) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G030082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F01AtanP3_exact : (q11EdgeS003G030082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G030082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G030082F01AtanP3 = N3.frac (47977186336010476741851716090808273020198312883013517462150933289) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8773662026903126
  have hBridge2 : q11EdgeS003G030082F01AtanP2 = N3.frac (13203523716291873811477829961937414156520241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ae61c94b70b7980d
  have hBridge3 : q11EdgeS003G030082F01AtanDown = N3.frac (60279891573) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60279891573 : Int) * (60279891573 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3633665328052636414329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F01AtanDown ^ 2) = (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) := pow_two q11EdgeS003G030082F01AtanDown
  have hBridge10 : (q11EdgeS003G030082F01AtanDown ^ 2) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13203523716291873811477829961937414156520241 : Int) * (3633665328052636414329 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (47977186336010476741851716090808273020198312883013517462150933289 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F01AtanP2 * (q11EdgeS003G030082F01AtanDown ^ 2)) = N3.frac (47977186336010476741851716090808273020198312883013517462150933289) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47977186336010476741851716090808273020198312883013517462150933289 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (47977186336010476741851716090808273020198312883013517462150933289 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F01AtanP2 * (q11EdgeS003G030082F01AtanDown ^ 2)) = q11EdgeS003G030082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F01AtanDown ^ 2) 2 q11EdgeS003G030082F01AtanP2 q11EdgeS003G030082F01AtanP3 q11EdgeS003G030082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_990381d987ff0c01 : q11EdgeS003G030082F01AtanP4 = N3.frac (174333038526681974239938872143138646071887913654294049140197476606325756892133842698081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G030082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F01AtanP4_exact : (q11EdgeS003G030082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G030082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G030082F01AtanP4 = N3.frac (174333038526681974239938872143138646071887913654294049140197476606325756892133842698081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_990381d987ff0c01
  have hBridge2 : q11EdgeS003G030082F01AtanP3 = N3.frac (47977186336010476741851716090808273020198312883013517462150933289) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8773662026903126
  have hBridge3 : q11EdgeS003G030082F01AtanDown = N3.frac (60279891573) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60279891573 : Int) * (60279891573 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3633665328052636414329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F01AtanDown ^ 2) = (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) := pow_two q11EdgeS003G030082F01AtanDown
  have hBridge10 : (q11EdgeS003G030082F01AtanDown ^ 2) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47977186336010476741851716090808273020198312883013517462150933289 : Int) * (3633665328052636414329 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (174333038526681974239938872143138646071887913654294049140197476606325756892133842698081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F01AtanP3 * (q11EdgeS003G030082F01AtanDown ^ 2)) = N3.frac (174333038526681974239938872143138646071887913654294049140197476606325756892133842698081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174333038526681974239938872143138646071887913654294049140197476606325756892133842698081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (174333038526681974239938872143138646071887913654294049140197476606325756892133842698081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F01AtanP3 * (q11EdgeS003G030082F01AtanDown ^ 2)) = q11EdgeS003G030082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F01AtanDown ^ 2) 3 q11EdgeS003G030082F01AtanP3 q11EdgeS003G030082F01AtanP4 q11EdgeS003G030082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3f66f356d2215006 : q11EdgeS003G030082F01AtanP5 = N3.frac (633467917628468758725378984663657078662041709316998045219818579858039528879834627509541786140747102769202649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G030082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F01AtanP5_exact : (q11EdgeS003G030082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G030082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G030082F01AtanP5 = N3.frac (633467917628468758725378984663657078662041709316998045219818579858039528879834627509541786140747102769202649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3f66f356d2215006
  have hBridge2 : q11EdgeS003G030082F01AtanP4 = N3.frac (174333038526681974239938872143138646071887913654294049140197476606325756892133842698081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_990381d987ff0c01
  have hBridge3 : q11EdgeS003G030082F01AtanDown = N3.frac (60279891573) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60279891573 : Int) * (60279891573 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3633665328052636414329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F01AtanDown ^ 2) = (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) := pow_two q11EdgeS003G030082F01AtanDown
  have hBridge10 : (q11EdgeS003G030082F01AtanDown ^ 2) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174333038526681974239938872143138646071887913654294049140197476606325756892133842698081 : Int) * (3633665328052636414329 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (633467917628468758725378984663657078662041709316998045219818579858039528879834627509541786140747102769202649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F01AtanP4 * (q11EdgeS003G030082F01AtanDown ^ 2)) = N3.frac (633467917628468758725378984663657078662041709316998045219818579858039528879834627509541786140747102769202649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (633467917628468758725378984663657078662041709316998045219818579858039528879834627509541786140747102769202649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (633467917628468758725378984663657078662041709316998045219818579858039528879834627509541786140747102769202649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F01AtanP4 * (q11EdgeS003G030082F01AtanDown ^ 2)) = q11EdgeS003G030082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F01AtanDown ^ 2) 4 q11EdgeS003G030082F01AtanP4 q11EdgeS003G030082F01AtanP5 q11EdgeS003G030082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9349e95b80220a80 : q11EdgeS003G030082F01AtanP6 = N3.frac (2301810408720270394088028014902275850580335179535859330335719800791030846795729906998995914173417298205147526288019965893728357521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G030082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F01AtanP6_exact : (q11EdgeS003G030082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G030082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G030082F01AtanP6 = N3.frac (2301810408720270394088028014902275850580335179535859330335719800791030846795729906998995914173417298205147526288019965893728357521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9349e95b80220a80
  have hBridge2 : q11EdgeS003G030082F01AtanP5 = N3.frac (633467917628468758725378984663657078662041709316998045219818579858039528879834627509541786140747102769202649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3f66f356d2215006
  have hBridge3 : q11EdgeS003G030082F01AtanDown = N3.frac (60279891573) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60279891573 : Int) * (60279891573 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3633665328052636414329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F01AtanDown ^ 2) = (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanDown) := pow_two q11EdgeS003G030082F01AtanDown
  have hBridge10 : (q11EdgeS003G030082F01AtanDown ^ 2) = N3.frac (3633665328052636414329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (633467917628468758725378984663657078662041709316998045219818579858039528879834627509541786140747102769202649 : Int) * (3633665328052636414329 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2301810408720270394088028014902275850580335179535859330335719800791030846795729906998995914173417298205147526288019965893728357521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F01AtanP5 * (q11EdgeS003G030082F01AtanDown ^ 2)) = N3.frac (2301810408720270394088028014902275850580335179535859330335719800791030846795729906998995914173417298205147526288019965893728357521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2301810408720270394088028014902275850580335179535859330335719800791030846795729906998995914173417298205147526288019965893728357521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2301810408720270394088028014902275850580335179535859330335719800791030846795729906998995914173417298205147526288019965893728357521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F01AtanP5 * (q11EdgeS003G030082F01AtanDown ^ 2)) = q11EdgeS003G030082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F01AtanDown ^ 2) 5 q11EdgeS003G030082F01AtanP5 q11EdgeS003G030082F01AtanP6 q11EdgeS003G030082F01AtanP5_exact hBridge19
def q11EdgeS003G030082F01AtanSeries : QI := ⟨((20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353 : Rat) / (455 * 2 ^ 507)), ((20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS003G030082F01AtanShifted : QI := ⟨((20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353 : Rat) / (455 * 2 ^ 507)), ((20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS003G030082F01AtanPositive : QI := ⟨((5314630780531964656714105617774861212998028148156155295858935967748308047023588608754108400962475841810822414834741404777184623415001242396663684512222800997851727660429 : Rat) / (8678436279296875 * 2 ^ 507)), ((5314630780535457028011490831361745991208538081972367913242260597305374656921421947899181471911753240189105082841061587507138260355589631602837037196036685283914526489203 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS003G030082F01AtanValue : QI := ⟨((1607028742349 : Rat) / 1099511627776), ((100439296397 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_d03a558d4a475c20 : q11EdgeS003G030082F01AtanSeries.lo = N3.frac (20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf13f3ad105722bc : q11EdgeS003G030082F01AtanSeries.hi = N3.frac (20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F01AtanSeries_exact : atser q11EdgeS003G030082F01AtanRatio = q11EdgeS003G030082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G030082F01AtanRatio q11EdgeS003G030082F01AtanDown q11EdgeS003G030082F01AtanUp q11EdgeS003G030082F01AtanH0 q11EdgeS003G030082F01AtanP6 q11EdgeS003G030082F01AtanSeries
    q11EdgeS003G030082F01AtanDown_exact q11EdgeS003G030082F01AtanUp_exact q11EdgeS003G030082F01AtanH0_exact q11EdgeS003G030082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F01AtanDown = N3.frac (60279891573) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G030082F01AtanUp = N3.frac (120559783147) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G030082F01AtanH0 = N3.frac (87909311274639827210578988316941982607911991221363054891267731360467250757945934893234940868338136444621187823813760543) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2b753f6b0e62db4a
  have hBridge7 : q11EdgeS003G030082F01AtanP6 = N3.frac (2301810408720270394088028014902275850580335179535859330335719800791030846795729906998995914173417298205147526288019965893728357521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9349e95b80220a80
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (60279891573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60279891573 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G030082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (60279891573 : Int) * (87909311274639827210578988316941982607911991221363054891267731360467250757945934893234940868338136444621187823813760543 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (5299163751892395208881156454297296470536586602750292790113666150922657654306383023560319566758489333582644921077961312877425604139 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanH0) = N3.frac (5299163751892395208881156454297296470536586602750292790113666150922657654306383023560319566758489333582644921077961312877425604139) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (60279891573 : Int) * (2301810408720270394088028014902275850580335179535859330335719800791030846795729906998995914173417298205147526288019965893728357521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (138752881859260713042868308955695616463918953748419088898017579280592499075744973273292847526243608654688900395111010712933103432081259070533 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanP6) = N3.frac (138752881859260713042868308955695616463918953748419088898017579280592499075744973273292847526243608654688900395111010712933103432081259070533) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (138752881859260713042868308955695616463918953748419088898017579280592499075744973273292847526243608654688900395111010712933103432081259070533 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (138752881859260713042868308955695616463918953748419088898017579280592499075744973273292847526243608654688900395111010712933103432081259070533 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanP6) / (13 : Rat)) = N3.frac (138752881859260713042868308955695616463918953748419088898017579280592499075744973273292847526243608654688900395111010712933103432081259070533) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((5299163751892395208881156454297296470536586602750292790113666150922657654306383023560319566758489333582644921077961312877425604139 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (138752881859260713042868308955695616463918953748419088898017579280592499075744973273292847526243608654688900395111010712933103432081259070533 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanH0) - ((q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanP6) / (13 : Rat))) = N3.frac (20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((5299163751892395208881156454297296470536586602750292790113666150922657654306383023560319566758489333582644921077961312877425604139 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (138752881859260713042868308955695616463918953748419088898017579280592499075744973273292847526243608654688900395111010712933103432081259070533 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (20820461616597960144852285294297386695246740179471606472277511562096776473904097741116529270790958702027205233983701561011840455590825073156406571564471663 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanH0) + ((q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanP6) / (13 : Rat))) = N3.frac (20820461616597960144852285294297386695246740179471606472277511562096776473904097741116529270790958702027205233983701561011840455590825073156406571564471663) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((120559783147 : Int) * 549755813888 - (60279891573 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G030082F01AtanUp - q11EdgeS003G030082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((20820461616597960144852285294297386695246740179471606472277511562096776473904097741116529270790958702027205233983701561011840455590825073156406571564471663 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanH0) + ((q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G030082F01AtanUp - q11EdgeS003G030082F01AtanDown)) = N3.frac (20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G030082F01AtanSeries.lo = N3.frac (20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d03a558d4a475c20
  have hBridge52 : q11EdgeS003G030082F01AtanSeries.hi = N3.frac (20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bf13f3ad105722bc
  have hInt53 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanH0) - ((q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanP6) / (13 : Rat))) = q11EdgeS003G030082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanH0) + ((q11EdgeS003G030082F01AtanDown * q11EdgeS003G030082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G030082F01AtanUp - q11EdgeS003G030082F01AtanDown)) = q11EdgeS003G030082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_317a90281bd778f0 : q11EdgeS003G030082F01AtanShifted.lo = N3.frac (20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b81e4feb59f047a7 : q11EdgeS003G030082F01AtanShifted.hi = N3.frac (20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F01AtanShifted_exact : atanS q11EdgeS003G030082F01AtanReduced = q11EdgeS003G030082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G030082F01AtanReduced q11EdgeS003G030082F01AtanRatio q11EdgeS003G030082F01AtanIndex q11EdgeS003G030082F01AtanSeries q11EdgeS003G030082F01AtanShifted
    q11EdgeS003G030082F01AtanIndex_exact q11EdgeS003G030082F01AtanRatio_exact q11EdgeS003G030082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F01AtanSeries.lo = N3.frac (20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d03a558d4a475c20
  have hBridge5 : q11EdgeS003G030082F01AtanSeries.hi = N3.frac (20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bf13f3ad105722bc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G030082F01AtanSeries.lo) = N3.frac (20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G030082F01AtanSeries.hi) = N3.frac (20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G030082F01AtanShifted.lo = N3.frac (20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_317a90281bd778f0
  have hBridge17 : q11EdgeS003G030082F01AtanShifted.hi = N3.frac (20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b81e4feb59f047a7
  have hInt18 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G030082F01AtanSeries.lo) = q11EdgeS003G030082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G030082F01AtanSeries.hi) = q11EdgeS003G030082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G030082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0834377c0be72304 : q11EdgeS003G030082F01AtanPositive.lo = N3.frac (5314630780531964656714105617774861212998028148156155295858935967748308047023588608754108400962475841810822414834741404777184623415001242396663684512222800997851727660429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c337ad0028af011 : q11EdgeS003G030082F01AtanPositive.hi = N3.frac (5314630780535457028011490831361745991208538081972367913242260597305374656921421947899181471911753240189105082841061587507138260355589631602837037196036685283914526489203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F01AtanPositive_exact : atanP q11EdgeS003G030082F01AtanMagnitude = q11EdgeS003G030082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G030082F01AtanMagnitude q11EdgeS003G030082F01AtanReduced q11EdgeS003G030082F01AtanShifted q11EdgeS003G030082F01AtanPositive
    q11EdgeS003G030082F01AtanReduced_exact q11EdgeS003G030082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F01AtanMagnitude = N3.frac (1206909438085544981) (132335790234375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt7 : (1 : Int) * 132335790234375000 < (1206909438085544981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074573647851169980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G030082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G030082F01AtanShifted.lo = N3.frac (20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_317a90281bd778f0
  have hBridge24 : q11EdgeS003G030082F01AtanShifted.hi = N3.frac (20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b81e4feb59f047a7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (20820461616771348278445275585469094060915183864666383346656486400187708653668446391160839983334261836413666274862329643734037722853694803250898291512513903 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5314630780531964656714105617774861212998028148156155295858935967748308047023588608754108400962475841810822414834741404777184623415001242396663684512222800997851727660429 : Int) * 100000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082F01AtanShifted.hi) = N3.frac (5314630780531964656714105617774861212998028148156155295858935967748308047023588608754108400962475841810822414834741404777184623415001242396663684512222800997851727660429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (20820461616588247443122137044384385913619841486319132145515122225873915243354456266181227122661828202700368181377873337984182684840919755916160883429534353 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5314630780535457028011490831361745991208538081972367913242260597305374656921421947899181471911753240189105082841061587507138260355589631602837037196036685283914526489203 : Int) * 200000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082F01AtanShifted.lo) = N3.frac (5314630780535457028011490831361745991208538081972367913242260597305374656921421947899181471911753240189105082841061587507138260355589631602837037196036685283914526489203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G030082F01AtanPositive.lo = N3.frac (5314630780531964656714105617774861212998028148156155295858935967748308047023588608754108400962475841810822414834741404777184623415001242396663684512222800997851727660429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0834377c0be72304
  have hBridge46 : q11EdgeS003G030082F01AtanPositive.hi = N3.frac (5314630780535457028011490831361745991208538081972367913242260597305374656921421947899181471911753240189105082841061587507138260355589631602837037196036685283914526489203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c337ad0028af011
  have hInt47 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (5314630780531964656714105617774861212998028148156155295858935967748308047023588608754108400962475841810822414834741404777184623415001242396663684512222800997851727660429 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5314630780531964656714105617774861212998028148156155295858935967748308047023588608754108400962475841810822414834741404777184623415001242396663684512222800997851727660429 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082F01AtanShifted.hi) = q11EdgeS003G030082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (5314630780535457028011490831361745991208538081972367913242260597305374656921421947899181471911753240189105082841061587507138260355589631602837037196036685283914526489203 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5314630780535457028011490831361745991208538081972367913242260597305374656921421947899181471911753240189105082841061587507138260355589631602837037196036685283914526489203 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082F01AtanShifted.lo) = q11EdgeS003G030082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G030082F01AtanValue_exact : atanI q11EdgeS003G030082F01AtanArgument = q11EdgeS003G030082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G030082F01AtanArgument q11EdgeS003G030082F01AtanMagnitude q11EdgeS003G030082F01AtanPositive q11EdgeS003G030082F01AtanValue
    q11EdgeS003G030082F01AtanMagnitude_exact q11EdgeS003G030082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F01AtanArgument = N3.frac (1206909438085544981) (132335790234375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt7 : (0 : Int) * 132335790234375000 ≤ (1206909438085544981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206909438085544981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G030082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082F01AtanPositive.lo = N3.frac (5314630780531964656714105617774861212998028148156155295858935967748308047023588608754108400962475841810822414834741404777184623415001242396663684512222800997851727660429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0834377c0be72304
  have hBridge10 : q11EdgeS003G030082F01AtanPositive.hi = N3.frac (5314630780535457028011490831361745991208538081972367913242260597305374656921421947899181471911753240189105082841061587507138260355589631602837037196036685283914526489203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c337ad0028af011
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1607028742349 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) ≤ (5314630780531964656714105617774861212998028148156155295858935967748308047023588608754108400962475841810822414834741404777184623415001242396663684512222800997851727660429 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3579467899261055705562028270427656938037503545150613605645699890298328440528505972451833996935545347309660430881474388496199122838396036723088376854870159012133972475904 rfl
  have hInt13 : (5314630780531964656714105617774861212998028148156155295858935967748308047023588608754108400962475841810822414834741404777184623415001242396663684512222800997851727660429 : Int) * 1099511627776 < ((1607028742349 : Int)+1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 56744812147012045551256182835423174898463571425544790875046136273304560848757021864298551912810100697305978488740045852418679232838958001678420149929840987866027524095 rfl
  have hBridge14 : (rdn q11EdgeS003G030082F01AtanPositive.lo) = N3.frac (1607028742349) 1099511627776 := root129_rdn_cert (1607028742349 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1607028742352 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (5314630780535457028011490831361745991208538081972367913242260597305374656921421947899181471911753240189105082841061587507138260355589631602837037196036685283914526489203 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 146945326431117366764573459096010433447531870447034015526717969579790216734732433722698721110833358373028381394132305356627937981417524689096942043485729395861018902527 rfl
  have hInt17 : (5314630780535457028011490831361745991208538081972367913242260597305374656921421947899181471911753240189105082841061587507138260355589631602837037196036685283914526489203 : Int) * 1099511627776 ≤ (1607028742352 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3489267384976950384348710994167069679488435246129124380994028056991842784642530560593433827737522089633938027976082128991989864089817470035669854961314270604138981097472 rfl
  have hBridge18 : (rup q11EdgeS003G030082F01AtanPositive.hi) = N3.frac (1607028742352) 1099511627776 := root129_rup_cert (1607028742352 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G030082F01AtanValue.lo = N3.frac (1607028742349) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G030082F01AtanValue.hi = N3.frac (100439296397) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1607028742349 : Int) * 1099511627776 = (1607028742349 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G030082F01AtanPositive.lo) = q11EdgeS003G030082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1607028742352 : Int) * 68719476736 = (100439296397 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G030082F01AtanPositive.hi) = q11EdgeS003G030082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G030082F01 : EV := ⟨⟨((2123832391091 : Rat) / 1099511627776), ((2123832391097 : Rat) / 1099511627776)⟩, ⟨((2959172649123 : Rat) / 2199023255552), ((2959172649125 : Rat) / 2199023255552)⟩, ⟨((1607028742349 : Rat) / 1099511627776), ((100439296397 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G030082F01AtU_exact : edge q11EdgeS003G030082F01U q11EdgeS003G030082Y = q11EdgeS003G030082F01 := by
  refine q11Edge082_exact q11EdgeS003G030082F01U q11EdgeS003G030082Y q11EdgeS003G030082F01LogArgument q11EdgeS003G030082F01AtanArgument q11EdgeS003G030082F01LogValue q11EdgeS003G030082F01AtanValue q11EdgeS003G030082F01
    q11EdgeS003G030082F01LogArgument_exact q11EdgeS003G030082F01AtanArgument_exact q11EdgeS003G030082F01LogValue_exact q11EdgeS003G030082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F01U = N3.frac (1206909438085544981) (316118710728845000) := rfl
  have hBridge5 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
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
  have hInt17 : 0 < (316118710728845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316118710728844999 rfl
  have hInt18 : (0 : Int) * 316118710728845000 ≤ (1206909438085544981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206909438085544981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G030082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63223742145769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63223742145768 rfl
  have hInt22 : (0 : Int) * 63223742145769 ≤ (26467158046875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26467158046875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G030082F01LogValue.lo = N3.frac (2959172649123) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G030082F01LogValue.hi = N3.frac (2959172649125) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2959172649123 : Int) * (2199023255552 : Int) = (2959172649123 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F01LogValue.lo) = N3.frac (2959172649123) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2959172649125 : Int) * (2199023255552 : Int) = (2959172649125 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F01LogValue.hi) = N3.frac (2959172649125) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G030082F01AtanValue.lo = N3.frac (1607028742349) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G030082F01AtanValue.hi = N3.frac (100439296397) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2959172649123 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (760149393571 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F01LogValue.lo) - (1 : Rat)) = N3.frac (760149393571) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (695152396407845682612797440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1206909438085544981 : Int) * (760149393571 : Int) * (695152396407845682612797440000 : Int) = (917431477455843388528192717151 : Int) * 316118710728845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F01LogValue.lo) - (1 : Rat))) = N3.frac (917431477455843388528192717151) (695152396407845682612797440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26467158046875 : Int) * (1607028742349 : Int) * (69515239640784568261279744 : Int) = (42533483709621746439609375 : Int) * 63223742145769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G030082Y * q11EdgeS003G030082F01AtanValue.lo) = N3.frac (42533483709621746439609375) (69515239640784568261279744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (695152396407845682612797440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (695152396407845682612797440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((917431477455843388528192717151 : Int) * 69515239640784568261279744 + (42533483709621746439609375 : Int) * 695152396407845682612797440000) * (695152396407845682612797440000 : Int) = (1342766314552060852924286467151 : Int) * 695152396407845682612797440000 * 69515239640784568261279744 := rfl
  have hBridge57 : ((q11EdgeS003G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F01AtanValue.lo)) = N3.frac (1342766314552060852924286467151) (695152396407845682612797440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2959172649125 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (760149393573 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F01LogValue.hi) - (1 : Rat)) = N3.frac (760149393573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (695152396407845682612797440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1206909438085544981 : Int) * (760149393573 : Int) * (695152396407845682612797440000 : Int) = (917431477458257207404363807113 : Int) * 316118710728845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F01LogValue.hi) - (1 : Rat))) = N3.frac (917431477458257207404363807113) (695152396407845682612797440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4344702477549035516329984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26467158046875 : Int) * (100439296397 : Int) * (4344702477549035516329984 : Int) = (2658342731856321744609375 : Int) * 63223742145769 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G030082Y * q11EdgeS003G030082F01AtanValue.hi) = N3.frac (2658342731856321744609375) (4344702477549035516329984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (695152396407845682612797440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4344702477549035516329984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (695152396407845682612797440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((917431477458257207404363807113 : Int) * 4344702477549035516329984 + (2658342731856321744609375 : Int) * 695152396407845682612797440000) * (695152396407845682612797440000 : Int) = (1342766314555268686541863807113 : Int) * 695152396407845682612797440000 * 4344702477549035516329984 := rfl
  have hBridge77 : ((q11EdgeS003G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F01AtanValue.hi)) = N3.frac (1342766314555268686541863807113) (695152396407845682612797440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (695152396407845682612797440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2123832391091 : Int) * 695152396407845682612797440000 ≤ (1342766314552060852924286467151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 403289358510471868880756146176 rfl
  have hInt80 : (1342766314552060852924286467151 : Int) * 1099511627776 < ((2123832391091 : Int)+1) * 695152396407845682612797440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291863037897373813732041293823 rfl
  have hBridge81 : (rdn ((q11EdgeS003G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F01AtanValue.lo))) = N3.frac (2123832391091) 1099511627776 := root129_rdn_cert (2123832391091 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (695152396407845682612797440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2123832391097 : Int)-1) * 695152396407845682612797440000 < (1342766314555268686541863807113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454577738968279203007522930687 rfl
  have hInt84 : (1342766314555268686541863807113 : Int) * 1099511627776 ≤ (2123832391097 : Int) * 695152396407845682612797440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 240574657439566479605274509312 rfl
  have hBridge85 : (rup ((q11EdgeS003G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F01AtanValue.hi))) = N3.frac (2123832391097) 1099511627776 := root129_rup_cert (2123832391097 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G030082F01.g.lo = N3.frac (2123832391091) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2123832391091 : Int) * 1099511627776 = (2123832391091 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F01AtanValue.lo))) = q11EdgeS003G030082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G030082F01.g.hi = N3.frac (2123832391097) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2123832391097 : Int) * 1099511627776 = (2123832391097 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F01AtanValue.hi))) = q11EdgeS003G030082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G030082F01.l.lo = N3.frac (2959172649123) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2959172649123 : Int) * 2199023255552 = (2959172649123 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F01LogValue.lo) = q11EdgeS003G030082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G030082F01.l.hi = N3.frac (2959172649125) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2959172649125 : Int) * 2199023255552 = (2959172649125 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F01LogValue.hi) = q11EdgeS003G030082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G030082F01.a.lo = N3.frac (1607028742349) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1607028742349 : Int) * 1099511627776 = (1607028742349 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G030082F01AtanValue.lo = q11EdgeS003G030082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G030082F01.a.hi = N3.frac (100439296397) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (100439296397 : Int) * 68719476736 = (100439296397 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G030082F01AtanValue.hi = q11EdgeS003G030082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G030082F01_exact : edge (q11EdgeS003G030082X + frequencyEdge 1) q11EdgeS003G030082Y = q11EdgeS003G030082F01 := by
  rw [q11EdgeS003G030082F01U_exact]
  exact q11EdgeS003G030082F01AtU_exact

end Li2Lean.P0.Q11Data
end
