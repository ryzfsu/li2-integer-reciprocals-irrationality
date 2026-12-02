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
def q11EdgeS003G030082F04U : Rat := ((2155265570272079981 : Rat) / 316118710728845000)
def q11EdgeS003G030082F04LogArgument : Rat := ((4662682439777190632362567496685960361 : Rat) / 99931039272867182911115034025000000)
def q11EdgeS003G030082F04AtanArgument : Rat := ((2155265570272079981 : Rat) / 132335790234375000)
theorem q11EdgeS003G030082F04U_exact : q11EdgeS003G030082X + frequencyEdge 4 = q11EdgeS003G030082F04U := by
  have hBridge1 : q11EdgeS003G030082X = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732731371992277481 : Int) * 2 + (9 : Int) * 316118710728845000) * (316118710728845000 : Int) = (2155265570272079981 : Int) * 316118710728845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G030082X + frequencyEdge 4) = N3.frac (2155265570272079981) (316118710728845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G030082F04U = N3.frac (2155265570272079981) (316118710728845000) := rfl
  have hInt9 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2155265570272079981 : Int) * 316118710728845000 = (2155265570272079981 : Int) * 316118710728845000 := rfl
  have hBridge12 : (q11EdgeS003G030082X + frequencyEdge 4) = q11EdgeS003G030082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G030082F04LogArgument_exact : q11EdgeS003G030082F04U ^ 2 + q11EdgeS003G030082Y ^ 2 = q11EdgeS003G030082F04LogArgument := by
  have hBridge1 : q11EdgeS003G030082F04U = N3.frac (2155265570272079981) (316118710728845000) := rfl
  have hInt2 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2155265570272079981 : Int) * (2155265570272079981 : Int) * (99931039272867182911115034025000000 : Int) = (4645169678400234130745135856060960361 : Int) * 316118710728845000 * 316118710728845000 := rfl
  have hBridge6 : (q11EdgeS003G030082F04U * q11EdgeS003G030082F04U) = N3.frac (4645169678400234130745135856060960361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F04U ^ 2) = (q11EdgeS003G030082F04U * q11EdgeS003G030082F04U) := pow_two q11EdgeS003G030082F04U
  have hBridge8 : (q11EdgeS003G030082F04U ^ 2) = N3.frac (4645169678400234130745135856060960361) (99931039272867182911115034025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4645169678400234130745135856060960361 : Int) * 3997241570914687316444601361 + (700510455078260064697265625 : Int) * 99931039272867182911115034025000000) * (99931039272867182911115034025000000 : Int) = (4662682439777190632362567496685960361 : Int) * 99931039272867182911115034025000000 * 3997241570914687316444601361 := rfl
  have hBridge21 : ((q11EdgeS003G030082F04U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = N3.frac (4662682439777190632362567496685960361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G030082F04LogArgument = N3.frac (4662682439777190632362567496685960361) (99931039272867182911115034025000000) := rfl
  have hInt23 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4662682439777190632362567496685960361 : Int) * 99931039272867182911115034025000000 = (4662682439777190632362567496685960361 : Int) * 99931039272867182911115034025000000 := rfl
  have hBridge26 : ((q11EdgeS003G030082F04U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = q11EdgeS003G030082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G030082F04AtanArgument_exact : q11EdgeS003G030082F04U / q11EdgeS003G030082Y = q11EdgeS003G030082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G030082F04U = N3.frac (2155265570272079981) (316118710728845000) := rfl
  have hBridge2 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26467158046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2155265570272079981 : Int) * 63223742145769 * (132335790234375000 : Int) = (2155265570272079981 : Int) * 316118710728845000 * (26467158046875 : Int) := rfl
  have hBridge8 : (q11EdgeS003G030082F04U / q11EdgeS003G030082Y) = N3.frac (2155265570272079981) (132335790234375000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G030082F04AtanArgument = N3.frac (2155265570272079981) (132335790234375000) := rfl
  have hInt10 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2155265570272079981 : Int) * 132335790234375000 = (2155265570272079981 : Int) * 132335790234375000 := rfl
  have hBridge13 : (q11EdgeS003G030082F04U / q11EdgeS003G030082Y) = q11EdgeS003G030082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G030082F04LogK : Int := 6
def q11EdgeS003G030082F04LogDown : Rat := ((801595529725 : Rat) / 1099511627776)
def q11EdgeS003G030082F04LogUp : Rat := ((400797764863 : Rat) / 549755813888)
def q11EdgeS003G030082F04LogY : Rat := ((-297916098051 : Rat) / 1901107157501)
theorem q11EdgeS003G030082F04LogK_exact : logRed q11EdgeS003G030082F04LogArgument = q11EdgeS003G030082F04LogK := by
  have hBridge1 : q11EdgeS003G030082F04LogArgument = N3.frac (4662682439777190632362567496685960361) (99931039272867182911115034025000000) := rfl
  have hInt2 : (99931039272867182911115034025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (26329411031750546054029685955273241 : Int) * 4662682439777190632362567496685960361 + (-1228504009972323871546344512873999130 : Int) * 99931039272867182911115034025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G030082F04LogArgument.num = (4662682439777190632362567496685960361 : Int) ∧ q11EdgeS003G030082F04LogArgument.den = (99931039272867182911115034025000000 : Nat) := N3.canonical hInt2 (26329411031750546054029685955273241) (-1228504009972323871546344512873999130) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 121 ≤ 4662682439777190632362567496685960361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4662682439777190632362567496685960361 : Nat) < 2 ^ (121 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4662682439777190632362567496685960361 = 121 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 99931039272867182911115034025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99931039272867182911115034025000000 : Nat) < 2 ^ (116 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99931039272867182911115034025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3197793256731749853155681088800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4662682439777190632362567496685960361 : Int) * 1 * (3197793256731749853155681088800000000 : Int) = (4662682439777190632362567496685960361 : Int) * 99931039272867182911115034025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G030082F04LogArgument / pow2z (5 : Int)) = N3.frac (4662682439777190632362567496685960361) (3197793256731749853155681088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3197793256731749853155681088800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3197793256731749853155681088799999999 rfl
  have hInt41 : (4 : Int) * 3197793256731749853155681088800000000 < (4662682439777190632362567496685960361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196874292404572484464978134857881082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G030082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (121 : Int) - 116 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G030082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G030082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4662682439777190632362567496685960361 : Int) - (Nat.log2 99931039272867182911115034025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G030082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G030082F04LogDown_exact : rdn (q11EdgeS003G030082F04LogArgument / pow2z q11EdgeS003G030082F04LogK) = q11EdgeS003G030082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G030082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G030082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F04LogArgument = N3.frac (4662682439777190632362567496685960361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6395586513463499706311362177600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4662682439777190632362567496685960361 : Int) * 1 * (6395586513463499706311362177600000000 : Int) = (4662682439777190632362567496685960361 : Int) * 99931039272867182911115034025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F04LogArgument / pow2z q11EdgeS003G030082F04LogK) = N3.frac (4662682439777190632362567496685960361) (6395586513463499706311362177600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6395586513463499706311362177600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (801595529725 : Int) * 6395586513463499706311362177600000000 ≤ (4662682439777190632362567496685960361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150071412187082352248232848922587136 rfl
  have hInt18 : (4662682439777190632362567496685960361 : Int) * 1099511627776 < ((801595529725 : Int)+1) * 6395586513463499706311362177600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6245515101276417354063129328677412863 rfl
  have hBridge19 : (rdn (q11EdgeS003G030082F04LogArgument / pow2z q11EdgeS003G030082F04LogK)) = N3.frac (801595529725) 1099511627776 := root129_rdn_cert (801595529725 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082F04LogDown = N3.frac (801595529725) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (801595529725 : Int) * 1099511627776 = (801595529725 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G030082F04LogArgument / pow2z q11EdgeS003G030082F04LogK)) = q11EdgeS003G030082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082F04LogUp_exact : rup (q11EdgeS003G030082F04LogArgument / pow2z q11EdgeS003G030082F04LogK) = q11EdgeS003G030082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G030082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G030082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F04LogArgument = N3.frac (4662682439777190632362567496685960361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6395586513463499706311362177600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4662682439777190632362567496685960361 : Int) * 1 * (6395586513463499706311362177600000000 : Int) = (4662682439777190632362567496685960361 : Int) * 99931039272867182911115034025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F04LogArgument / pow2z q11EdgeS003G030082F04LogK) = N3.frac (4662682439777190632362567496685960361) (6395586513463499706311362177600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6395586513463499706311362177600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((801595529726 : Int)-1) * 6395586513463499706311362177600000000 < (4662682439777190632362567496685960361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150071412187082352248232848922587135 rfl
  have hInt18 : (4662682439777190632362567496685960361 : Int) * 1099511627776 ≤ (801595529726 : Int) * 6395586513463499706311362177600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6245515101276417354063129328677412864 rfl
  have hBridge19 : (rup (q11EdgeS003G030082F04LogArgument / pow2z q11EdgeS003G030082F04LogK)) = N3.frac (801595529726) 1099511627776 := root129_rup_cert (801595529726 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082F04LogUp = N3.frac (400797764863) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (801595529726 : Int) * 549755813888 = (400797764863 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G030082F04LogArgument / pow2z q11EdgeS003G030082F04LogK)) = q11EdgeS003G030082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082F04LogY_exact : logCoordinate q11EdgeS003G030082F04LogDown = q11EdgeS003G030082F04LogY := by
  have hBridge1 : q11EdgeS003G030082F04LogDown = N3.frac (801595529725) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((801595529725 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-297916098051 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G030082F04LogDown - (1 : Rat)) = N3.frac (-297916098051) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((801595529725 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1901107157501 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G030082F04LogDown + (1 : Rat)) = N3.frac (1901107157501) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-297916098051 : Int) * 1099511627776 * (1901107157501 : Int) = (-297916098051 : Int) * 1099511627776 * (1901107157501 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G030082F04LogDown - (1 : Rat)) / (q11EdgeS003G030082F04LogDown + (1 : Rat))) = N3.frac (-297916098051) (1901107157501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G030082F04LogDown = ((q11EdgeS003G030082F04LogDown - (1 : Rat)) / (q11EdgeS003G030082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G030082F04LogDown = N3.frac (-297916098051) (1901107157501) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G030082F04LogY = N3.frac (-297916098051) (1901107157501) := rfl
  have hInt23 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-297916098051 : Int) * 1901107157501 = (-297916098051 : Int) * 1901107157501 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G030082F04LogDown = q11EdgeS003G030082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G030082F04LogH0 : Rat := ((21763433274660108784653446897807033683414436369872330292184058439595460053096676939999679562777013479771266779236214779585092 : Rat) / 21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035)
def q11EdgeS003G030082F04LogH1 : Rat := ((6061580296935004778113002457293153642359708069753645178016635193340133430555848926866723788567529571 : Rat) / 17916042108130863769653231228392602804995009335497108222912513693675762191198144640791600060387300105)
def q11EdgeS003G030082F04LogH2 : Rat := ((336383935371644165804709543800431828859767586251155388167074767641686113312 : Rat) / 1652371234566459640200530747440769093051103492203116017655953041755784325035)
def q11EdgeS003G030082F04LogH3 : Rat := ((13317007368555809193108791198122153842664808935061 : Rat) / 91437517740045140396281200868740021301882862910007)
def q11EdgeS003G030082F04LogH4 : Rat := ((3686825334601659058200220 : Rat) / 32527875818713788185085009)
def q11EdgeS003G030082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082F04LogP1 : Rat := ((88754001477933045998601 : Rat) / 3614208424301532020565001)
def q11EdgeS003G030082F04LogP2 : Rat := ((7877272778344941313405754762702859337293957201 : Rat) / 13062502534292162913754457266962860185983266130001)
def q11EdgeS003G030082F04LogP3 : Rat := ((699139479811308672791216007605032775095177319780932263254689999875801 : Rat) / 47210606701898846862872307069736259801460099777231886218741515478736695001)
def q11EdgeS003G030082F04LogP4 : Rat := ((62051426424454230920316421431260254251227710871445777374497875730281183019888882310019754401 : Rat) / 170628972458389178758602202175167645761857231766639125932500130415959639916172806102777143432260001)
def q11EdgeS003G030082F04LogP5 : Rat := ((5507312392583864475153484113792893146478088761353385397241889073985751673784238589464684321044541395690117809593001 : Rat) / 616688669689024258172089936651626787710868001832696676182536788789303975394614666303919590993046640262282704083102352825001)
def q11EdgeS003G030082F04LogP6 : Rat := ((488796012230827287265086233213129705732317746776848005360259739253023135794186240790380610956647485276220589312862983772061513395425391601 : Rat) / 2228841385161376314856792262190536070560404856458454756925129486452292850355666701487089122839883181926927750789809498002408902412156170480498390001)
theorem q11EdgeS003G030082F04LogH6_exact : hsum (q11EdgeS003G030082F04LogY ^ 2) 6 0 = q11EdgeS003G030082F04LogH6 := by
  have hBridge1 : q11EdgeS003G030082F04LogY = N3.frac (-297916098051) (1901107157501) := rfl
  have hInt2 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-297916098051 : Int) * (-297916098051 : Int) * (3614208424301532020565001 : Int) = (88754001477933045998601 : Int) * 1901107157501 * 1901107157501 := rfl
  have hBridge6 : (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) = N3.frac (88754001477933045998601) (3614208424301532020565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F04LogY ^ 2) = (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) := pow_two q11EdgeS003G030082F04LogY
  have hBridge8 : (q11EdgeS003G030082F04LogY ^ 2) = N3.frac (88754001477933045998601) (3614208424301532020565001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G030082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G030082F04LogH5_exact : hsum (q11EdgeS003G030082F04LogY ^ 2) 5 1 = q11EdgeS003G030082F04LogH5 := by
  have hBridge1 : q11EdgeS003G030082F04LogY = N3.frac (-297916098051) (1901107157501) := rfl
  have hInt2 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-297916098051 : Int) * (-297916098051 : Int) * (3614208424301532020565001 : Int) = (88754001477933045998601 : Int) * 1901107157501 * 1901107157501 := rfl
  have hBridge6 : (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) = N3.frac (88754001477933045998601) (3614208424301532020565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F04LogY ^ 2) = (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) := pow_two q11EdgeS003G030082F04LogY
  have hBridge8 : (q11EdgeS003G030082F04LogY ^ 2) = N3.frac (88754001477933045998601) (3614208424301532020565001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88754001477933045998601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3614208424301532020565001 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH6)) = q11EdgeS003G030082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F04LogY ^ 2) 5 0 q11EdgeS003G030082F04LogH6 q11EdgeS003G030082F04LogH5 q11EdgeS003G030082F04LogH6_exact hBridge32
theorem q11EdgeS003G030082F04LogH4_exact : hsum (q11EdgeS003G030082F04LogY ^ 2) 4 2 = q11EdgeS003G030082F04LogH4 := by
  have hBridge1 : q11EdgeS003G030082F04LogY = N3.frac (-297916098051) (1901107157501) := rfl
  have hInt2 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-297916098051 : Int) * (-297916098051 : Int) * (3614208424301532020565001 : Int) = (88754001477933045998601 : Int) * 1901107157501 * 1901107157501 := rfl
  have hBridge6 : (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) = N3.frac (88754001477933045998601) (3614208424301532020565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F04LogY ^ 2) = (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) := pow_two q11EdgeS003G030082F04LogY
  have hBridge8 : (q11EdgeS003G030082F04LogY ^ 2) = N3.frac (88754001477933045998601) (3614208424301532020565001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F04LogH4 = N3.frac (3686825334601659058200220) (32527875818713788185085009) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88754001477933045998601 : Int) * (1 : Int) * (3614208424301532020565001 : Int) = (8068545588903004181691 : Int) * 3614208424301532020565001 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH5) = N3.frac (8068545588903004181691) (3614208424301532020565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32527875818713788185085009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3614208424301532020565001 + (8068545588903004181691 : Int) * 9) * (32527875818713788185085009 : Int) = (3686825334601659058200220 : Int) * 9 * 3614208424301532020565001 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH5)) = N3.frac (3686825334601659058200220) (32527875818713788185085009) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32527875818713788185085009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32527875818713788185085009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3686825334601659058200220 : Int) * 32527875818713788185085009 = (3686825334601659058200220 : Int) * 32527875818713788185085009 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH5)) = q11EdgeS003G030082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F04LogY ^ 2) 4 1 q11EdgeS003G030082F04LogH5 q11EdgeS003G030082F04LogH4 q11EdgeS003G030082F04LogH5_exact hBridge32
theorem q11EdgeS003G030082F04LogH3_exact : hsum (q11EdgeS003G030082F04LogY ^ 2) 3 3 = q11EdgeS003G030082F04LogH3 := by
  have hBridge1 : q11EdgeS003G030082F04LogY = N3.frac (-297916098051) (1901107157501) := rfl
  have hInt2 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-297916098051 : Int) * (-297916098051 : Int) * (3614208424301532020565001 : Int) = (88754001477933045998601 : Int) * 1901107157501 * 1901107157501 := rfl
  have hBridge6 : (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) = N3.frac (88754001477933045998601) (3614208424301532020565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F04LogY ^ 2) = (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) := pow_two q11EdgeS003G030082F04LogY
  have hBridge8 : (q11EdgeS003G030082F04LogY ^ 2) = N3.frac (88754001477933045998601) (3614208424301532020565001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F04LogH3 = N3.frac (13317007368555809193108791198122153842664808935061) (91437517740045140396281200868740021301882862910007) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F04LogH4 = N3.frac (3686825334601659058200220) (32527875818713788185085009) := rfl
  have hInt19 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32527875818713788185085009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13062502534292162913754457266962860185983266130001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88754001477933045998601 : Int) * (3686825334601659058200220 : Int) * (13062502534292162913754457266962860185983266130001 : Int) = (36357833466235182764904847308470522383077543580 : Int) * 3614208424301532020565001 * 32527875818713788185085009 := rfl
  have hBridge23 : ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH4) = N3.frac (36357833466235182764904847308470522383077543580) (13062502534292162913754457266962860185983266130001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13062502534292162913754457266962860185983266130001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91437517740045140396281200868740021301882862910007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13062502534292162913754457266962860185983266130001 + (36357833466235182764904847308470522383077543580 : Int) * 7) * (91437517740045140396281200868740021301882862910007 : Int) = (13317007368555809193108791198122153842664808935061 : Int) * 7 * 13062502534292162913754457266962860185983266130001 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH4)) = N3.frac (13317007368555809193108791198122153842664808935061) (91437517740045140396281200868740021301882862910007) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91437517740045140396281200868740021301882862910007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91437517740045140396281200868740021301882862910007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13317007368555809193108791198122153842664808935061 : Int) * 91437517740045140396281200868740021301882862910007 = (13317007368555809193108791198122153842664808935061 : Int) * 91437517740045140396281200868740021301882862910007 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH4)) = q11EdgeS003G030082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F04LogY ^ 2) 3 2 q11EdgeS003G030082F04LogH4 q11EdgeS003G030082F04LogH3 q11EdgeS003G030082F04LogH4_exact hBridge32
theorem q11EdgeS003G030082F04LogH2_exact : hsum (q11EdgeS003G030082F04LogY ^ 2) 2 4 = q11EdgeS003G030082F04LogH2 := by
  have hBridge1 : q11EdgeS003G030082F04LogY = N3.frac (-297916098051) (1901107157501) := rfl
  have hInt2 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-297916098051 : Int) * (-297916098051 : Int) * (3614208424301532020565001 : Int) = (88754001477933045998601 : Int) * 1901107157501 * 1901107157501 := rfl
  have hBridge6 : (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) = N3.frac (88754001477933045998601) (3614208424301532020565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F04LogY ^ 2) = (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) := pow_two q11EdgeS003G030082F04LogY
  have hBridge8 : (q11EdgeS003G030082F04LogY ^ 2) = N3.frac (88754001477933045998601) (3614208424301532020565001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F04LogH2 = N3.frac (336383935371644165804709543800431828859767586251155388167074767641686113312) (1652371234566459640200530747440769093051103492203116017655953041755784325035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F04LogH3 = N3.frac (13317007368555809193108791198122153842664808935061) (91437517740045140396281200868740021301882862910007) := rfl
  have hInt19 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91437517740045140396281200868740021301882862910007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330474246913291928040106149488153818610220698440623203531190608351156865007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88754001477933045998601 : Int) * (13317007368555809193108791198122153842664808935061 : Int) * (330474246913291928040106149488153818610220698440623203531190608351156865007 : Int) = (1181937691670447552920678862455602049909377562106436927176831858105849661 : Int) * 3614208424301532020565001 * 91437517740045140396281200868740021301882862910007 := rfl
  have hBridge23 : ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH3) = N3.frac (1181937691670447552920678862455602049909377562106436927176831858105849661) (330474246913291928040106149488153818610220698440623203531190608351156865007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (330474246913291928040106149488153818610220698440623203531190608351156865007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1652371234566459640200530747440769093051103492203116017655953041755784325035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 330474246913291928040106149488153818610220698440623203531190608351156865007 + (1181937691670447552920678862455602049909377562106436927176831858105849661 : Int) * 5) * (1652371234566459640200530747440769093051103492203116017655953041755784325035 : Int) = (336383935371644165804709543800431828859767586251155388167074767641686113312 : Int) * 5 * 330474246913291928040106149488153818610220698440623203531190608351156865007 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH3)) = N3.frac (336383935371644165804709543800431828859767586251155388167074767641686113312) (1652371234566459640200530747440769093051103492203116017655953041755784325035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1652371234566459640200530747440769093051103492203116017655953041755784325035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1652371234566459640200530747440769093051103492203116017655953041755784325035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (336383935371644165804709543800431828859767586251155388167074767641686113312 : Int) * 1652371234566459640200530747440769093051103492203116017655953041755784325035 = (336383935371644165804709543800431828859767586251155388167074767641686113312 : Int) * 1652371234566459640200530747440769093051103492203116017655953041755784325035 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH3)) = q11EdgeS003G030082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F04LogY ^ 2) 2 3 q11EdgeS003G030082F04LogH3 q11EdgeS003G030082F04LogH2 q11EdgeS003G030082F04LogH3_exact hBridge32
theorem q11EdgeS003G030082F04LogH1_exact : hsum (q11EdgeS003G030082F04LogY ^ 2) 1 5 = q11EdgeS003G030082F04LogH1 := by
  have hBridge1 : q11EdgeS003G030082F04LogY = N3.frac (-297916098051) (1901107157501) := rfl
  have hInt2 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-297916098051 : Int) * (-297916098051 : Int) * (3614208424301532020565001 : Int) = (88754001477933045998601 : Int) * 1901107157501 * 1901107157501 := rfl
  have hBridge6 : (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) = N3.frac (88754001477933045998601) (3614208424301532020565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F04LogY ^ 2) = (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) := pow_two q11EdgeS003G030082F04LogY
  have hBridge8 : (q11EdgeS003G030082F04LogY ^ 2) = N3.frac (88754001477933045998601) (3614208424301532020565001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F04LogH1 = N3.frac (6061580296935004778113002457293153642359708069753645178016635193340133430555848926866723788567529571) (17916042108130863769653231228392602804995009335497108222912513693675762191198144640791600060387300105) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F04LogH2 = N3.frac (336383935371644165804709543800431828859767586251155388167074767641686113312) (1652371234566459640200530747440769093051103492203116017655953041755784325035) := rfl
  have hInt19 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1652371234566459640200530747440769093051103492203116017655953041755784325035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5972014036043621256551077076130867601665003111832369407637504564558587397066048213597200020129100035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88754001477933045998601 : Int) * (336383935371644165804709543800431828859767586251155388167074767641686113312 : Int) * (5972014036043621256551077076130867601665003111832369407637504564558587397066048213597200020129100035 : Int) = (29855420297127840520641793720762013564901652640425256793043542927182011163266904423174589479476512 : Int) * 3614208424301532020565001 * 1652371234566459640200530747440769093051103492203116017655953041755784325035 := rfl
  have hBridge23 : ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH2) = N3.frac (29855420297127840520641793720762013564901652640425256793043542927182011163266904423174589479476512) (5972014036043621256551077076130867601665003111832369407637504564558587397066048213597200020129100035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5972014036043621256551077076130867601665003111832369407637504564558587397066048213597200020129100035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17916042108130863769653231228392602804995009335497108222912513693675762191198144640791600060387300105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5972014036043621256551077076130867601665003111832369407637504564558587397066048213597200020129100035 + (29855420297127840520641793720762013564901652640425256793043542927182011163266904423174589479476512 : Int) * 3) * (17916042108130863769653231228392602804995009335497108222912513693675762191198144640791600060387300105 : Int) = (6061580296935004778113002457293153642359708069753645178016635193340133430555848926866723788567529571 : Int) * 3 * 5972014036043621256551077076130867601665003111832369407637504564558587397066048213597200020129100035 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH2)) = N3.frac (6061580296935004778113002457293153642359708069753645178016635193340133430555848926866723788567529571) (17916042108130863769653231228392602804995009335497108222912513693675762191198144640791600060387300105) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17916042108130863769653231228392602804995009335497108222912513693675762191198144640791600060387300105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17916042108130863769653231228392602804995009335497108222912513693675762191198144640791600060387300105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6061580296935004778113002457293153642359708069753645178016635193340133430555848926866723788567529571 : Int) * 17916042108130863769653231228392602804995009335497108222912513693675762191198144640791600060387300105 = (6061580296935004778113002457293153642359708069753645178016635193340133430555848926866723788567529571 : Int) * 17916042108130863769653231228392602804995009335497108222912513693675762191198144640791600060387300105 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH2)) = q11EdgeS003G030082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F04LogY ^ 2) 1 4 q11EdgeS003G030082F04LogH2 q11EdgeS003G030082F04LogH1 q11EdgeS003G030082F04LogH2_exact hBridge32
theorem q11EdgeS003G030082F04LogH0_exact : hsum (q11EdgeS003G030082F04LogY ^ 2) 0 6 = q11EdgeS003G030082F04LogH0 := by
  have hBridge1 : q11EdgeS003G030082F04LogY = N3.frac (-297916098051) (1901107157501) := rfl
  have hInt2 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-297916098051 : Int) * (-297916098051 : Int) * (3614208424301532020565001 : Int) = (88754001477933045998601 : Int) * 1901107157501 * 1901107157501 := rfl
  have hBridge6 : (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) = N3.frac (88754001477933045998601) (3614208424301532020565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F04LogY ^ 2) = (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) := pow_two q11EdgeS003G030082F04LogY
  have hBridge8 : (q11EdgeS003G030082F04LogY ^ 2) = N3.frac (88754001477933045998601) (3614208424301532020565001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F04LogH0 = N3.frac (21763433274660108784653446897807033683414436369872330292184058439595460053096676939999679562777013479771266779236214779585092) (21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F04LogH1 = N3.frac (6061580296935004778113002457293153642359708069753645178016635193340133430555848926866723788567529571) (17916042108130863769653231228392602804995009335497108222912513693675762191198144640791600060387300105) := rfl
  have hInt19 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17916042108130863769653231228392602804995009335497108222912513693675762191198144640791600060387300105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88754001477933045998601 : Int) * (6061580296935004778113002457293153642359708069753645178016635193340133430555848926866723788567529571 : Int) * (21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035 : Int) = (179329835544259748630299115000096113534056305727946625795270831969820914285163619362493878020381070591372136327632430710057 : Int) * 3614208424301532020565001 * 17916042108130863769653231228392602804995009335497108222912513693675762191198144640791600060387300105 := rfl
  have hBridge23 : ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH1) = N3.frac (179329835544259748630299115000096113534056305727946625795270831969820914285163619362493878020381070591372136327632430710057) (21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035 + (179329835544259748630299115000096113534056305727946625795270831969820914285163619362493878020381070591372136327632430710057 : Int) * 1) * (21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035 : Int) = (21763433274660108784653446897807033683414436369872330292184058439595460053096676939999679562777013479771266779236214779585092 : Int) * 1 * 21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH1)) = N3.frac (21763433274660108784653446897807033683414436369872330292184058439595460053096676939999679562777013479771266779236214779585092) (21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21763433274660108784653446897807033683414436369872330292184058439595460053096676939999679562777013479771266779236214779585092 : Int) * 21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035 = (21763433274660108784653446897807033683414436369872330292184058439595460053096676939999679562777013479771266779236214779585092 : Int) * 21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082F04LogY ^ 2) * q11EdgeS003G030082F04LogH1)) = q11EdgeS003G030082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F04LogY ^ 2) 0 5 q11EdgeS003G030082F04LogH1 q11EdgeS003G030082F04LogH0 q11EdgeS003G030082F04LogH1_exact hBridge32
theorem q11EdgeS003G030082F04LogP0_exact : (q11EdgeS003G030082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G030082F04LogP0 := by
  have hBridge1 : q11EdgeS003G030082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G030082F04LogP1_exact : (q11EdgeS003G030082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G030082F04LogP1 := by
  have hBridge1 : q11EdgeS003G030082F04LogP1 = N3.frac (88754001477933045998601) (3614208424301532020565001) := rfl
  have hBridge2 : q11EdgeS003G030082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082F04LogY = N3.frac (-297916098051) (1901107157501) := rfl
  have hInt4 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-297916098051 : Int) * (-297916098051 : Int) * (3614208424301532020565001 : Int) = (88754001477933045998601 : Int) * 1901107157501 * 1901107157501 := rfl
  have hBridge8 : (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) = N3.frac (88754001477933045998601) (3614208424301532020565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F04LogY ^ 2) = (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) := pow_two q11EdgeS003G030082F04LogY
  have hBridge10 : (q11EdgeS003G030082F04LogY ^ 2) = N3.frac (88754001477933045998601) (3614208424301532020565001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (88754001477933045998601 : Int) * (3614208424301532020565001 : Int) = (88754001477933045998601 : Int) * 1 * 3614208424301532020565001 := rfl
  have hBridge15 : (q11EdgeS003G030082F04LogP0 * (q11EdgeS003G030082F04LogY ^ 2)) = N3.frac (88754001477933045998601) (3614208424301532020565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88754001477933045998601 : Int) * 3614208424301532020565001 = (88754001477933045998601 : Int) * 3614208424301532020565001 := rfl
  have hBridge19 : (q11EdgeS003G030082F04LogP0 * (q11EdgeS003G030082F04LogY ^ 2)) = q11EdgeS003G030082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F04LogY ^ 2) 0 q11EdgeS003G030082F04LogP0 q11EdgeS003G030082F04LogP1 q11EdgeS003G030082F04LogP0_exact hBridge19
theorem q11EdgeS003G030082F04LogP2_exact : (q11EdgeS003G030082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G030082F04LogP2 := by
  have hBridge1 : q11EdgeS003G030082F04LogP2 = N3.frac (7877272778344941313405754762702859337293957201) (13062502534292162913754457266962860185983266130001) := rfl
  have hBridge2 : q11EdgeS003G030082F04LogP1 = N3.frac (88754001477933045998601) (3614208424301532020565001) := rfl
  have hBridge3 : q11EdgeS003G030082F04LogY = N3.frac (-297916098051) (1901107157501) := rfl
  have hInt4 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-297916098051 : Int) * (-297916098051 : Int) * (3614208424301532020565001 : Int) = (88754001477933045998601 : Int) * 1901107157501 * 1901107157501 := rfl
  have hBridge8 : (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) = N3.frac (88754001477933045998601) (3614208424301532020565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F04LogY ^ 2) = (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) := pow_two q11EdgeS003G030082F04LogY
  have hBridge10 : (q11EdgeS003G030082F04LogY ^ 2) = N3.frac (88754001477933045998601) (3614208424301532020565001) := hBridge9.trans hBridge8
  have hInt11 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13062502534292162913754457266962860185983266130001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88754001477933045998601 : Int) * (88754001477933045998601 : Int) * (13062502534292162913754457266962860185983266130001 : Int) = (7877272778344941313405754762702859337293957201 : Int) * 3614208424301532020565001 * 3614208424301532020565001 := rfl
  have hBridge15 : (q11EdgeS003G030082F04LogP1 * (q11EdgeS003G030082F04LogY ^ 2)) = N3.frac (7877272778344941313405754762702859337293957201) (13062502534292162913754457266962860185983266130001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13062502534292162913754457266962860185983266130001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13062502534292162913754457266962860185983266130001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7877272778344941313405754762702859337293957201 : Int) * 13062502534292162913754457266962860185983266130001 = (7877272778344941313405754762702859337293957201 : Int) * 13062502534292162913754457266962860185983266130001 := rfl
  have hBridge19 : (q11EdgeS003G030082F04LogP1 * (q11EdgeS003G030082F04LogY ^ 2)) = q11EdgeS003G030082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F04LogY ^ 2) 1 q11EdgeS003G030082F04LogP1 q11EdgeS003G030082F04LogP2 q11EdgeS003G030082F04LogP1_exact hBridge19
theorem q11EdgeS003G030082F04LogP3_exact : (q11EdgeS003G030082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G030082F04LogP3 := by
  have hBridge1 : q11EdgeS003G030082F04LogP3 = N3.frac (699139479811308672791216007605032775095177319780932263254689999875801) (47210606701898846862872307069736259801460099777231886218741515478736695001) := rfl
  have hBridge2 : q11EdgeS003G030082F04LogP2 = N3.frac (7877272778344941313405754762702859337293957201) (13062502534292162913754457266962860185983266130001) := rfl
  have hBridge3 : q11EdgeS003G030082F04LogY = N3.frac (-297916098051) (1901107157501) := rfl
  have hInt4 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-297916098051 : Int) * (-297916098051 : Int) * (3614208424301532020565001 : Int) = (88754001477933045998601 : Int) * 1901107157501 * 1901107157501 := rfl
  have hBridge8 : (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) = N3.frac (88754001477933045998601) (3614208424301532020565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F04LogY ^ 2) = (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) := pow_two q11EdgeS003G030082F04LogY
  have hBridge10 : (q11EdgeS003G030082F04LogY ^ 2) = N3.frac (88754001477933045998601) (3614208424301532020565001) := hBridge9.trans hBridge8
  have hInt11 : (13062502534292162913754457266962860185983266130001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47210606701898846862872307069736259801460099777231886218741515478736695001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7877272778344941313405754762702859337293957201 : Int) * (88754001477933045998601 : Int) * (47210606701898846862872307069736259801460099777231886218741515478736695001 : Int) = (699139479811308672791216007605032775095177319780932263254689999875801 : Int) * 13062502534292162913754457266962860185983266130001 * 3614208424301532020565001 := rfl
  have hBridge15 : (q11EdgeS003G030082F04LogP2 * (q11EdgeS003G030082F04LogY ^ 2)) = N3.frac (699139479811308672791216007605032775095177319780932263254689999875801) (47210606701898846862872307069736259801460099777231886218741515478736695001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47210606701898846862872307069736259801460099777231886218741515478736695001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47210606701898846862872307069736259801460099777231886218741515478736695001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (699139479811308672791216007605032775095177319780932263254689999875801 : Int) * 47210606701898846862872307069736259801460099777231886218741515478736695001 = (699139479811308672791216007605032775095177319780932263254689999875801 : Int) * 47210606701898846862872307069736259801460099777231886218741515478736695001 := rfl
  have hBridge19 : (q11EdgeS003G030082F04LogP2 * (q11EdgeS003G030082F04LogY ^ 2)) = q11EdgeS003G030082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F04LogY ^ 2) 2 q11EdgeS003G030082F04LogP2 q11EdgeS003G030082F04LogP3 q11EdgeS003G030082F04LogP2_exact hBridge19
theorem q11EdgeS003G030082F04LogP4_exact : (q11EdgeS003G030082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G030082F04LogP4 := by
  have hBridge1 : q11EdgeS003G030082F04LogP4 = N3.frac (62051426424454230920316421431260254251227710871445777374497875730281183019888882310019754401) (170628972458389178758602202175167645761857231766639125932500130415959639916172806102777143432260001) := rfl
  have hBridge2 : q11EdgeS003G030082F04LogP3 = N3.frac (699139479811308672791216007605032775095177319780932263254689999875801) (47210606701898846862872307069736259801460099777231886218741515478736695001) := rfl
  have hBridge3 : q11EdgeS003G030082F04LogY = N3.frac (-297916098051) (1901107157501) := rfl
  have hInt4 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-297916098051 : Int) * (-297916098051 : Int) * (3614208424301532020565001 : Int) = (88754001477933045998601 : Int) * 1901107157501 * 1901107157501 := rfl
  have hBridge8 : (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) = N3.frac (88754001477933045998601) (3614208424301532020565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F04LogY ^ 2) = (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) := pow_two q11EdgeS003G030082F04LogY
  have hBridge10 : (q11EdgeS003G030082F04LogY ^ 2) = N3.frac (88754001477933045998601) (3614208424301532020565001) := hBridge9.trans hBridge8
  have hInt11 : (47210606701898846862872307069736259801460099777231886218741515478736695001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (170628972458389178758602202175167645761857231766639125932500130415959639916172806102777143432260001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (699139479811308672791216007605032775095177319780932263254689999875801 : Int) * (88754001477933045998601 : Int) * (170628972458389178758602202175167645761857231766639125932500130415959639916172806102777143432260001 : Int) = (62051426424454230920316421431260254251227710871445777374497875730281183019888882310019754401 : Int) * 47210606701898846862872307069736259801460099777231886218741515478736695001 * 3614208424301532020565001 := rfl
  have hBridge15 : (q11EdgeS003G030082F04LogP3 * (q11EdgeS003G030082F04LogY ^ 2)) = N3.frac (62051426424454230920316421431260254251227710871445777374497875730281183019888882310019754401) (170628972458389178758602202175167645761857231766639125932500130415959639916172806102777143432260001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (170628972458389178758602202175167645761857231766639125932500130415959639916172806102777143432260001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (170628972458389178758602202175167645761857231766639125932500130415959639916172806102777143432260001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62051426424454230920316421431260254251227710871445777374497875730281183019888882310019754401 : Int) * 170628972458389178758602202175167645761857231766639125932500130415959639916172806102777143432260001 = (62051426424454230920316421431260254251227710871445777374497875730281183019888882310019754401 : Int) * 170628972458389178758602202175167645761857231766639125932500130415959639916172806102777143432260001 := rfl
  have hBridge19 : (q11EdgeS003G030082F04LogP3 * (q11EdgeS003G030082F04LogY ^ 2)) = q11EdgeS003G030082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F04LogY ^ 2) 3 q11EdgeS003G030082F04LogP3 q11EdgeS003G030082F04LogP4 q11EdgeS003G030082F04LogP3_exact hBridge19
theorem q11EdgeS003G030082F04LogP5_exact : (q11EdgeS003G030082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G030082F04LogP5 := by
  have hBridge1 : q11EdgeS003G030082F04LogP5 = N3.frac (5507312392583864475153484113792893146478088761353385397241889073985751673784238589464684321044541395690117809593001) (616688669689024258172089936651626787710868001832696676182536788789303975394614666303919590993046640262282704083102352825001) := rfl
  have hBridge2 : q11EdgeS003G030082F04LogP4 = N3.frac (62051426424454230920316421431260254251227710871445777374497875730281183019888882310019754401) (170628972458389178758602202175167645761857231766639125932500130415959639916172806102777143432260001) := rfl
  have hBridge3 : q11EdgeS003G030082F04LogY = N3.frac (-297916098051) (1901107157501) := rfl
  have hInt4 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-297916098051 : Int) * (-297916098051 : Int) * (3614208424301532020565001 : Int) = (88754001477933045998601 : Int) * 1901107157501 * 1901107157501 := rfl
  have hBridge8 : (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) = N3.frac (88754001477933045998601) (3614208424301532020565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F04LogY ^ 2) = (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) := pow_two q11EdgeS003G030082F04LogY
  have hBridge10 : (q11EdgeS003G030082F04LogY ^ 2) = N3.frac (88754001477933045998601) (3614208424301532020565001) := hBridge9.trans hBridge8
  have hInt11 : (170628972458389178758602202175167645761857231766639125932500130415959639916172806102777143432260001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (616688669689024258172089936651626787710868001832696676182536788789303975394614666303919590993046640262282704083102352825001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62051426424454230920316421431260254251227710871445777374497875730281183019888882310019754401 : Int) * (88754001477933045998601 : Int) * (616688669689024258172089936651626787710868001832696676182536788789303975394614666303919590993046640262282704083102352825001 : Int) = (5507312392583864475153484113792893146478088761353385397241889073985751673784238589464684321044541395690117809593001 : Int) * 170628972458389178758602202175167645761857231766639125932500130415959639916172806102777143432260001 * 3614208424301532020565001 := rfl
  have hBridge15 : (q11EdgeS003G030082F04LogP4 * (q11EdgeS003G030082F04LogY ^ 2)) = N3.frac (5507312392583864475153484113792893146478088761353385397241889073985751673784238589464684321044541395690117809593001) (616688669689024258172089936651626787710868001832696676182536788789303975394614666303919590993046640262282704083102352825001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (616688669689024258172089936651626787710868001832696676182536788789303975394614666303919590993046640262282704083102352825001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (616688669689024258172089936651626787710868001832696676182536788789303975394614666303919590993046640262282704083102352825001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5507312392583864475153484113792893146478088761353385397241889073985751673784238589464684321044541395690117809593001 : Int) * 616688669689024258172089936651626787710868001832696676182536788789303975394614666303919590993046640262282704083102352825001 = (5507312392583864475153484113792893146478088761353385397241889073985751673784238589464684321044541395690117809593001 : Int) * 616688669689024258172089936651626787710868001832696676182536788789303975394614666303919590993046640262282704083102352825001 := rfl
  have hBridge19 : (q11EdgeS003G030082F04LogP4 * (q11EdgeS003G030082F04LogY ^ 2)) = q11EdgeS003G030082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F04LogY ^ 2) 4 q11EdgeS003G030082F04LogP4 q11EdgeS003G030082F04LogP5 q11EdgeS003G030082F04LogP4_exact hBridge19
theorem q11EdgeS003G030082F04LogP6_exact : (q11EdgeS003G030082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G030082F04LogP6 := by
  have hBridge1 : q11EdgeS003G030082F04LogP6 = N3.frac (488796012230827287265086233213129705732317746776848005360259739253023135794186240790380610956647485276220589312862983772061513395425391601) (2228841385161376314856792262190536070560404856458454756925129486452292850355666701487089122839883181926927750789809498002408902412156170480498390001) := rfl
  have hBridge2 : q11EdgeS003G030082F04LogP5 = N3.frac (5507312392583864475153484113792893146478088761353385397241889073985751673784238589464684321044541395690117809593001) (616688669689024258172089936651626787710868001832696676182536788789303975394614666303919590993046640262282704083102352825001) := rfl
  have hBridge3 : q11EdgeS003G030082F04LogY = N3.frac (-297916098051) (1901107157501) := rfl
  have hInt4 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-297916098051 : Int) * (-297916098051 : Int) * (3614208424301532020565001 : Int) = (88754001477933045998601 : Int) * 1901107157501 * 1901107157501 := rfl
  have hBridge8 : (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) = N3.frac (88754001477933045998601) (3614208424301532020565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F04LogY ^ 2) = (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) := pow_two q11EdgeS003G030082F04LogY
  have hBridge10 : (q11EdgeS003G030082F04LogY ^ 2) = N3.frac (88754001477933045998601) (3614208424301532020565001) := hBridge9.trans hBridge8
  have hInt11 : (616688669689024258172089936651626787710868001832696676182536788789303975394614666303919590993046640262282704083102352825001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2228841385161376314856792262190536070560404856458454756925129486452292850355666701487089122839883181926927750789809498002408902412156170480498390001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5507312392583864475153484113792893146478088761353385397241889073985751673784238589464684321044541395690117809593001 : Int) * (88754001477933045998601 : Int) * (2228841385161376314856792262190536070560404856458454756925129486452292850355666701487089122839883181926927750789809498002408902412156170480498390001 : Int) = (488796012230827287265086233213129705732317746776848005360259739253023135794186240790380610956647485276220589312862983772061513395425391601 : Int) * 616688669689024258172089936651626787710868001832696676182536788789303975394614666303919590993046640262282704083102352825001 * 3614208424301532020565001 := rfl
  have hBridge15 : (q11EdgeS003G030082F04LogP5 * (q11EdgeS003G030082F04LogY ^ 2)) = N3.frac (488796012230827287265086233213129705732317746776848005360259739253023135794186240790380610956647485276220589312862983772061513395425391601) (2228841385161376314856792262190536070560404856458454756925129486452292850355666701487089122839883181926927750789809498002408902412156170480498390001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2228841385161376314856792262190536070560404856458454756925129486452292850355666701487089122839883181926927750789809498002408902412156170480498390001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2228841385161376314856792262190536070560404856458454756925129486452292850355666701487089122839883181926927750789809498002408902412156170480498390001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (488796012230827287265086233213129705732317746776848005360259739253023135794186240790380610956647485276220589312862983772061513395425391601 : Int) * 2228841385161376314856792262190536070560404856458454756925129486452292850355666701487089122839883181926927750789809498002408902412156170480498390001 = (488796012230827287265086233213129705732317746776848005360259739253023135794186240790380610956647485276220589312862983772061513395425391601 : Int) * 2228841385161376314856792262190536070560404856458454756925129486452292850355666701487089122839883181926927750789809498002408902412156170480498390001 := rfl
  have hBridge19 : (q11EdgeS003G030082F04LogP5 * (q11EdgeS003G030082F04LogY ^ 2)) = q11EdgeS003G030082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F04LogY ^ 2) 5 q11EdgeS003G030082F04LogP5 q11EdgeS003G030082F04LogP6 q11EdgeS003G030082F04LogP5_exact hBridge19
def q11EdgeS003G030082F04LogPositive : QI := ⟨((528159460959 : Rat) / 137438953472), ((4225275687829 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G030082F04LogPositive_exact : logPos q11EdgeS003G030082F04LogArgument q11EdgeS003G030082F04LogK = q11EdgeS003G030082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G030082F04LogArgument q11EdgeS003G030082F04LogK q11EdgeS003G030082F04LogDown q11EdgeS003G030082F04LogUp q11EdgeS003G030082F04LogY q11EdgeS003G030082F04LogH0 q11EdgeS003G030082F04LogP6 q11EdgeS003G030082F04LogPositive
    q11EdgeS003G030082F04LogDown_exact q11EdgeS003G030082F04LogUp_exact q11EdgeS003G030082F04LogY_exact q11EdgeS003G030082F04LogH0_exact q11EdgeS003G030082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F04LogDown = N3.frac (801595529725) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G030082F04LogUp = N3.frac (400797764863) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G030082F04LogY = N3.frac (-297916098051) (1901107157501) := rfl
  have hBridge7 : q11EdgeS003G030082F04LogH0 = N3.frac (21763433274660108784653446897807033683414436369872330292184058439595460053096676939999679562777013479771266779236214779585092) (21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035) := rfl
  have hBridge8 : q11EdgeS003G030082F04LogP6 = N3.frac (488796012230827287265086233213129705732317746776848005360259739253023135794186240790380610956647485276220589312862983772061513395425391601) (2228841385161376314856792262190536070560404856458454756925129486452292850355666701487089122839883181926927750789809498002408902412156170480498390001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (801595529725 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801595529724 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G030082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1901107157501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1901107157500 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-297916098051 : Int) * 1 < (0 : Int) * 1901107157501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297916098050 rfl
  have hBridge16 : q11EdgeS003G030082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G030082F04LogY) = N3.frac (297916098051) (1901107157501) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-297916098051) (1901107157501))
  have hInt18 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41033693536345090177512197434610547602538053896335077281661960682270792934914329656408757679268009704373123043138592416267399693911887535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-297916098051 : Int) * (21763433274660108784653446897807033683414436369872330292184058439595460053096676939999679562777013479771266779236214779585092 : Int) * (41033693536345090177512197434610547602538053896335077281661960682270792934914329656408757679268009704373123043138592416267399693911887535 : Int) = (-6483677121380036982387142730062202023705554918035785653678163433029635137952803273439215180532857557688485418855415133164967621369855692 : Int) * 1901107157501 * 21584103439115849036023147782806937569880380064144383666388787607625639138811513320637185684756632409179894642908582348875035 := rfl
  have hBridge22 : (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogH0) = N3.frac (-6483677121380036982387142730062202023705554918035785653678163433029635137952803273439215180532857557688485418855415133164967621369855692) (41033693536345090177512197434610547602538053896335077281661960682270792934914329656408757679268009704373123043138592416267399693911887535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41033693536345090177512197434610547602538053896335077281661960682270792934914329656408757679268009704373123043138592416267399693911887535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41033693536345090177512197434610547602538053896335077281661960682270792934914329656408757679268009704373123043138592416267399693911887535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6483677121380036982387142730062202023705554918035785653678163433029635137952803273439215180532857557688485418855415133164967621369855692 : Int) * (41033693536345090177512197434610547602538053896335077281661960682270792934914329656408757679268009704373123043138592416267399693911887535 : Int) = (-12967354242760073964774285460124404047411109836071571307356326866059270275905606546878430361065715115376970837710830266329935242739711384 : Int) * 1 * 41033693536345090177512197434610547602538053896335077281661960682270792934914329656408757679268009704373123043138592416267399693911887535 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogH0)) = N3.frac (-12967354242760073964774285460124404047411109836071571307356326866059270275905606546878430361065715115376970837710830266329935242739711384) (41033693536345090177512197434610547602538053896335077281661960682270792934914329656408757679268009704373123043138592416267399693911887535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2228841385161376314856792262190536070560404856458454756925129486452292850355666701487089122839883181926927750789809498002408902412156170480498390001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4237266310264735646110382733455901544766501244781488844636744813065678349583686679731876691972785732747996872193810042464651326115471519610677859568608030547501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (297916098051 : Int) * (488796012230827287265086233213129705732317746776848005360259739253023135794186240790380610956647485276220589312862983772061513395425391601 : Int) * (4237266310264735646110382733455901544766501244781488844636744813065678349583686679731876691972785732747996872193810042464651326115471519610677859568608030547501 : Int) = (145620200706696937357711773882893002193529950608258839581630914058131334021432275867062125831369877133793111904435891388965899659115000899058587869651 : Int) * 1901107157501 * 2228841385161376314856792262190536070560404856458454756925129486452292850355666701487089122839883181926927750789809498002408902412156170480498390001 := rfl
  have hBridge32 : ((-q11EdgeS003G030082F04LogY) * q11EdgeS003G030082F04LogP6) = N3.frac (145620200706696937357711773882893002193529950608258839581630914058131334021432275867062125831369877133793111904435891388965899659115000899058587869651) (4237266310264735646110382733455901544766501244781488844636744813065678349583686679731876691972785732747996872193810042464651326115471519610677859568608030547501) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1901107157501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-297916098051 : Int) * (-297916098051 : Int) * (3614208424301532020565001 : Int) = (88754001477933045998601 : Int) * 1901107157501 * 1901107157501 := rfl
  have hBridge37 : (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) = N3.frac (88754001477933045998601) (3614208424301532020565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G030082F04LogY ^ 2) = (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogY) := pow_two q11EdgeS003G030082F04LogY
  have hBridge39 : (q11EdgeS003G030082F04LogY ^ 2) = N3.frac (88754001477933045998601) (3614208424301532020565001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3614208424301532020565001 - (88754001477933045998601 : Int) * 1) * (3614208424301532020565001 : Int) = (3525454422823598974566400 : Int) * 1 * 3614208424301532020565001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G030082F04LogY ^ 2)) = N3.frac (3525454422823598974566400) (3614208424301532020565001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4237266310264735646110382733455901544766501244781488844636744813065678349583686679731876691972785732747996872193810042464651326115471519610677859568608030547501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3614208424301532020565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4133211896071312108671567811540205532839510521545735512668649272364954044540570893147201805747238977202023245241834158309920238023394869450286559338888062566400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3525454422823598974566400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (145620200706696937357711773882893002193529950608258839581630914058131334021432275867062125831369877133793111904435891388965899659115000899058587869651 : Int) * 3614208424301532020565001 * (4133211896071312108671567811540205532839510521545735512668649272364954044540570893147201805747238977202023245241834158309920238023394869450286559338888062566400 : Int) = (145620200706696937357711773882893002193529950608258839581630914058131334021432275867062125831369877133793111904435891388965899659115000899058587869651 : Int) * 4237266310264735646110382733455901544766501244781488844636744813065678349583686679731876691972785732747996872193810042464651326115471519610677859568608030547501 * (3525454422823598974566400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G030082F04LogY) * q11EdgeS003G030082F04LogP6) / ((1 : Rat) - (q11EdgeS003G030082F04LogY ^ 2))) = N3.frac (145620200706696937357711773882893002193529950608258839581630914058131334021432275867062125831369877133793111904435891388965899659115000899058587869651) (4133211896071312108671567811540205532839510521545735512668649272364954044540570893147201805747238977202023245241834158309920238023394869450286559338888062566400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4133211896071312108671567811540205532839510521545735512668649272364954044540570893147201805747238977202023245241834158309920238023394869450286559338888062566400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2066605948035656054335783905770102766419755260772867756334324636182477022270285446573600902873619488601011622620917079154960119011697434725143279669444031283200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (145620200706696937357711773882893002193529950608258839581630914058131334021432275867062125831369877133793111904435891388965899659115000899058587869651 : Int) * (2066605948035656054335783905770102766419755260772867756334324636182477022270285446573600902873619488601011622620917079154960119011697434725143279669444031283200 : Int) = (145620200706696937357711773882893002193529950608258839581630914058131334021432275867062125831369877133793111904435891388965899659115000899058587869651 : Int) * 1 * 4133211896071312108671567811540205532839510521545735512668649272364954044540570893147201805747238977202023245241834158309920238023394869450286559338888062566400 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G030082F04LogY) * q11EdgeS003G030082F04LogP6) / ((1 : Rat) - (q11EdgeS003G030082F04LogY ^ 2)))) = N3.frac (145620200706696937357711773882893002193529950608258839581630914058131334021432275867062125831369877133793111904435891388965899659115000899058587869651) (2066605948035656054335783905770102766419755260772867756334324636182477022270285446573600902873619488601011622620917079154960119011697434725143279669444031283200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G030082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G030082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G030082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G030082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((400797764863 : Int) * 1099511627776 - (801595529725 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G030082F04LogUp - q11EdgeS003G030082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (801595529725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (801595529725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (801595529725 : Int) = (1 : Int) * 1099511627776 * (801595529725 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G030082F04LogUp - q11EdgeS003G030082F04LogDown) / q11EdgeS003G030082F04LogDown) = N3.frac (1) (801595529725) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (41033693536345090177512197434610547602538053896335077281661960682270792934914329656408757679268009704373123043138592416267399693911887535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2066605948035656054335783905770102766419755260772867756334324636182477022270285446573600902873619488601011622620917079154960119011697434725143279669444031283200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12967354242760073964774285460124404047411109836071571307356326866059270275905606546878430361065715115376970837710830266329935242739711384 : Int) * 2066605948035656054335783905770102766419755260772867756334324636182477022270285446573600902873619488601011622620917079154960119011697434725143279669444031283200 - (145620200706696937357711773882893002193529950608258839581630914058131334021432275867062125831369877133793111904435891388965899659115000899058587869651 : Int) * 41033693536345090177512197434610547602538053896335077281661960682270792934914329656408757679268009704373123043138592416267399693911887535) * (14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400 : Int) = (-4571581637765227795080581581097722863105243734747701258622930938079766754013544799614549708066222449054998890824659459955089690823486754412073267734039369477317 : Int) * 41033693536345090177512197434610547602538053896335077281661960682270792934914329656408757679268009704373123043138592416267399693911887535 * 2066605948035656054335783905770102766419755260772867756334324636182477022270285446573600902873619488601011622620917079154960119011697434725143279669444031283200 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082F04LogY) * q11EdgeS003G030082F04LogP6) / ((1 : Rat) - (q11EdgeS003G030082F04LogY ^ 2))))) = N3.frac (-4571581637765227795080581581097722863105243734747701258622930938079766754013544799614549708066222449054998890824659459955089690823486754412073267734039369477317) (14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G030082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (275921662068359229666719195182623278902784096248818860899739693704172881238784754295639158632570961383954646269729987222380081807744637357254084733698048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4571581637765227795080581581097722863105243734747701258622930938079766754013544799614549708066222449054998890824659459955089690823486754412073267734039369477317 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400) * (275921662068359229666719195182623278902784096248818860899739693704172881238784754295639158632570961383954646269729987222380081807744637357254084733698048000000000000000000000 : Int) = (1060329932842760877745078714403921424886624891786397310848934177062327963891104442791446049026609935730675847706319835979302825632489505152991281296882698918007875977246867471 : Int) * 14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082F04LogY) * q11EdgeS003G030082F04LogP6) / ((1 : Rat) - (q11EdgeS003G030082F04LogY ^ 2))))) + ((q11EdgeS003G030082F04LogK : Rat) * L2.lo)) = N3.frac (1060329932842760877745078714403921424886624891786397310848934177062327963891104442791446049026609935730675847706319835979302825632489505152991281296882698918007875977246867471) (275921662068359229666719195182623278902784096248818860899739693704172881238784754295639158632570961383954646269729987222380081807744637357254084733698048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (41033693536345090177512197434610547602538053896335077281661960682270792934914329656408757679268009704373123043138592416267399693911887535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2066605948035656054335783905770102766419755260772867756334324636182477022270285446573600902873619488601011622620917079154960119011697434725143279669444031283200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12967354242760073964774285460124404047411109836071571307356326866059270275905606546878430361065715115376970837710830266329935242739711384 : Int) * 2066605948035656054335783905770102766419755260772867756334324636182477022270285446573600902873619488601011622620917079154960119011697434725143279669444031283200 + (145620200706696937357711773882893002193529950608258839581630914058131334021432275867062125831369877133793111904435891388965899659115000899058587869651 : Int) * 41033693536345090177512197434610547602538053896335077281661960682270792934914329656408757679268009704373123043138592416267399693911887535) * (14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400 : Int) = (-4571581635726544985186824458089758028744741704038281950107307183936933957199706123314497845927352687415820610951555893292987211377964159184463255147219139302203 : Int) * 41033693536345090177512197434610547602538053896335077281661960682270792934914329656408757679268009704373123043138592416267399693911887535 * 2066605948035656054335783905770102766419755260772867756334324636182477022270285446573600902873619488601011622620917079154960119011697434725143279669444031283200 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082F04LogY) * q11EdgeS003G030082F04LogP6) / ((1 : Rat) - (q11EdgeS003G030082F04LogY ^ 2))))) = N3.frac (-4571581635726544985186824458089758028744741704038281950107307183936933957199706123314497845927352687415820610951555893292987211377964159184463255147219139302203) (14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (801595529725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4571581635726544985186824458089758028744741704038281950107307183936933957199706123314497845927352687415820610951555893292987211377964159184463255147219139302203 : Int) * 801595529725 + (1 : Int) * 14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400) * (14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400 : Int) = (-4571581635708498175917301130122261250748172370232247810143890143943859197349968814880941887917902341837279047160268270467856792011733928136648909698929341633339 : Int) * 14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400 * 801595529725 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082F04LogY) * q11EdgeS003G030082F04LogP6) / ((1 : Rat) - (q11EdgeS003G030082F04LogY ^ 2))))) + ((q11EdgeS003G030082F04LogUp - q11EdgeS003G030082F04LogDown) / q11EdgeS003G030082F04LogDown)) = N3.frac (-4571581635708498175917301130122261250748172370232247810143890143943859197349968814880941887917902341837279047160268270467856792011733928136648909698929341633339) (14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G030082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (275921662068359229666719195182623278902784096248818860899739693704172881238784754295639158632570961383954646269729987222380081807744637357254084733698048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4571581635708498175917301130122261250748172370232247810143890143943859197349968814880941887917902341837279047160268270467856792011733928136648909698929341633339 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400) * (275921662068359229666719195182623278902784096248818860899739693704172881238784754295639158632570961383954646269729987222380081807744637357254084733698048000000000000000000000 : Int) = (1060329932881989882018494812060037131647778576184243490137200750302386252511664471238659638791847211731152896228984539501192996434831564166356696546394442846963602939262337009 : Int) * 14466241636249592380350487340390719364938286825410074294340272453277339155891998126015206320115336420207081358346419554084720833081882043076002957686108218982400 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082F04LogY) * q11EdgeS003G030082F04LogP6) / ((1 : Rat) - (q11EdgeS003G030082F04LogY ^ 2))))) + ((q11EdgeS003G030082F04LogUp - q11EdgeS003G030082F04LogDown) / q11EdgeS003G030082F04LogDown)) + ((q11EdgeS003G030082F04LogK : Rat) * L2.hi)) = N3.frac (1060329932881989882018494812060037131647778576184243490137200750302386252511664471238659638791847211731152896228984539501192996434831564166356696546394442846963602939262337009) (275921662068359229666719195182623278902784096248818860899739693704172881238784754295639158632570961383954646269729987222380081807744637357254084733698048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (275921662068359229666719195182623278902784096248818860899739693704172881238784754295639158632570961383954646269729987222380081807744637357254084733698048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4225275687672 : Int) * 275921662068359229666719195182623278902784096248818860899739693704172881238784754295639158632570961383954646269729987222380081807744637357254084733698048000000000000000000000 ≤ (1060329932842760877745078714403921424886624891786397310848934177062327963891104442791446049026609935730675847706319835979302825632489505152991281296882698918007875977246867471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73033744646898850124099043817729105708411640269334494785501673692156755952012672124026735323020403991517501278807508040993056960170003464423847066889418931029992036154474496 rfl
  have hInt115 : (1060329932842760877745078714403921424886624891786397310848934177062327963891104442791446049026609935730675847706319835979302825632489505152991281296882698918007875977246867471 : Int) * 1099511627776 < ((4225275687672 : Int)+1) * 275921662068359229666719195182623278902784096248818860899739693704172881238784754295639158632570961383954646269729987222380081807744637357254084733698048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202887917421460379542620151364894173194372455979484366114238020012016125286772082171612423309550557392437144990922479181387024847574633892830237666808629068970007963845525503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082F04LogY) * q11EdgeS003G030082F04LogP6) / ((1 : Rat) - (q11EdgeS003G030082F04LogY ^ 2))))) + ((q11EdgeS003G030082F04LogK : Rat) * L2.lo))) = N3.frac (4225275687672) 1099511627776 := root129_rdn_cert (4225275687672 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (275921662068359229666719195182623278902784096248818860899739693704172881238784754295639158632570961383954646269729987222380081807744637357254084733698048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4225275687829 : Int)-1) * 275921662068359229666719195182623278902784096248818860899739693704172881238784754295639158632570961383954646269729987222380081807744637357254084733698048000000000000000000000 < (1060329932881989882018494812060037131647778576184243490137200750302386252511664471238659638791847211731152896228984539501192996434831564166356696546394442846963602939262337009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162000806678252720153463617685273972849719603157909275012120786153961781418270776328649022798649001777796881614831248527485553884866836625617385164590982774070225455477161983 rfl
  have hInt119 : (1060329932881989882018494812060037131647778576184243490137200750302386252511664471238659638791847211731152896228984539501192996434831564166356696546394442846963602939262337009 : Int) * 1099511627776 ≤ (4225275687829 : Int) * 275921662068359229666719195182623278902784096248818860899739693704172881238784754295639158632570961383954646269729987222380081807744637357254084733698048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113920855390106509513255577497349306053064493090909585887618907550211099820513977966990135833921959606157764654898738694894527922877800731636699569107065225929774544522838016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082F04LogY) * q11EdgeS003G030082F04LogP6) / ((1 : Rat) - (q11EdgeS003G030082F04LogY ^ 2))))) + ((q11EdgeS003G030082F04LogUp - q11EdgeS003G030082F04LogDown) / q11EdgeS003G030082F04LogDown)) + ((q11EdgeS003G030082F04LogK : Rat) * L2.hi))) = N3.frac (4225275687829) 1099511627776 := root129_rup_cert (4225275687829 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G030082F04LogPositive.lo = N3.frac (528159460959) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G030082F04LogPositive.hi = N3.frac (4225275687829) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4225275687672 : Int) * 137438953472 = (528159460959 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082F04LogY) * q11EdgeS003G030082F04LogP6) / ((1 : Rat) - (q11EdgeS003G030082F04LogY ^ 2))))) + ((q11EdgeS003G030082F04LogK : Rat) * L2.lo))) = q11EdgeS003G030082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4225275687829 : Int) * 1099511627776 = (4225275687829 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G030082F04LogY * q11EdgeS003G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082F04LogY) * q11EdgeS003G030082F04LogP6) / ((1 : Rat) - (q11EdgeS003G030082F04LogY ^ 2))))) + ((q11EdgeS003G030082F04LogUp - q11EdgeS003G030082F04LogDown) / q11EdgeS003G030082F04LogDown)) + ((q11EdgeS003G030082F04LogK : Rat) * L2.hi))) = q11EdgeS003G030082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G030082F04LogValue : QI := ⟨((528159460959 : Rat) / 137438953472), ((4225275687829 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G030082F04LogValue_exact : logI q11EdgeS003G030082F04LogArgument = q11EdgeS003G030082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G030082F04LogArgument q11EdgeS003G030082F04LogK q11EdgeS003G030082F04LogPositive q11EdgeS003G030082F04LogValue q11EdgeS003G030082F04LogK_exact q11EdgeS003G030082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F04LogArgument = N3.frac (4662682439777190632362567496685960361) (99931039272867182911115034025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99931039272867182911115034025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99931039272867182911115034024999999 rfl
  have hInt7 : (0 : Int) * 99931039272867182911115034025000000 < (4662682439777190632362567496685960361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4662682439777190632362567496685960360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G030082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082F04LogPositive.lo = N3.frac (528159460959) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G030082F04LogPositive.hi = N3.frac (4225275687829) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G030082F04LogValue.lo = N3.frac (528159460959) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G030082F04LogValue.hi = N3.frac (4225275687829) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (528159460959 : Int) * 137438953472 = (528159460959 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G030082F04LogPositive.lo = q11EdgeS003G030082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4225275687829 : Int) * 1099511627776 = (4225275687829 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G030082F04LogPositive.hi = q11EdgeS003G030082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G030082F04AtanMagnitude : Rat := ((2155265570272079981 : Rat) / 132335790234375000)
def q11EdgeS003G030082F04AtanReduced : Rat := ((132335790234375000 : Rat) / 2155265570272079981)
def q11EdgeS003G030082F04AtanRatio : Rat := ((132335790234375000 : Rat) / 2155265570272079981)
def q11EdgeS003G030082F04AtanDown : Rat := ((67511281273 : Rat) / 1099511627776)
def q11EdgeS003G030082F04AtanUp : Rat := ((33755640637 : Rat) / 549755813888)
def q11EdgeS003G030082F04AtanIndex : Nat := 0
theorem q11EdgeS003G030082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G030082F04AtanArgument = q11EdgeS003G030082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G030082F04AtanArgument = N3.frac (2155265570272079981) (132335790234375000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt5 : (0 : Int) * 132335790234375000 ≤ (2155265570272079981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2155265570272079981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G030082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G030082F04AtanMagnitude = N3.frac (2155265570272079981) (132335790234375000) := rfl
  have hInt8 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2155265570272079981 : Int) * 132335790234375000 = (2155265570272079981 : Int) * 132335790234375000 := rfl
  have hBridge11 : q11EdgeS003G030082F04AtanArgument = q11EdgeS003G030082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G030082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G030082F04AtanMagnitude = q11EdgeS003G030082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G030082F04AtanMagnitude = N3.frac (2155265570272079981) (132335790234375000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt5 : (1 : Int) * 132335790234375000 < (2155265570272079981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2022929780037704980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G030082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2155265570272079981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2155265570272079981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 132335790234375000 * (2155265570272079981 : Int) = (132335790234375000 : Int) * 1 * (2155265570272079981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G030082F04AtanMagnitude) = N3.frac (132335790234375000) (2155265570272079981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G030082F04AtanReduced = N3.frac (132335790234375000) (2155265570272079981) := rfl
  have hInt14 : (2155265570272079981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2155265570272079981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (132335790234375000 : Int) * 2155265570272079981 = (132335790234375000 : Int) * 2155265570272079981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G030082F04AtanMagnitude) = q11EdgeS003G030082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G030082F04AtanIndex_exact : atIdx q11EdgeS003G030082F04AtanReduced = q11EdgeS003G030082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G030082F04AtanReduced = N3.frac (132335790234375000) (2155265570272079981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2155265570272079981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2155265570272079980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (132335790234375000 : Int) * 8 < (1 : Int) * 2155265570272079981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1096579248397079980 rfl
  have hBridge13 : q11EdgeS003G030082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G030082F04AtanIndex]
theorem q11EdgeS003G030082F04AtanRatio_exact : (q11EdgeS003G030082F04AtanReduced - (q11EdgeS003G030082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G030082F04AtanReduced * ((q11EdgeS003G030082F04AtanIndex : Rat) / 4)) = q11EdgeS003G030082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G030082F04AtanReduced = N3.frac (132335790234375000) (2155265570272079981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G030082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G030082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G030082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G030082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2155265570272079981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2155265570272079981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((132335790234375000 : Int) * 1 - (0 : Int) * 2155265570272079981) * (2155265570272079981 : Int) = (132335790234375000 : Int) * 2155265570272079981 * 1 := rfl
  have hBridge16 : (q11EdgeS003G030082F04AtanReduced - ((q11EdgeS003G030082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (132335790234375000) (2155265570272079981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2155265570272079981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132335790234375000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2155265570272079981 * 1 := rfl
  have hBridge22 : (q11EdgeS003G030082F04AtanReduced * ((q11EdgeS003G030082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G030082F04AtanReduced * ((q11EdgeS003G030082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2155265570272079981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2155265570272079981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (132335790234375000 : Int) * 1 * (2155265570272079981 : Int) = (132335790234375000 : Int) * 2155265570272079981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082F04AtanReduced - ((q11EdgeS003G030082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082F04AtanReduced * ((q11EdgeS003G030082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (132335790234375000) (2155265570272079981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G030082F04AtanRatio = N3.frac (132335790234375000) (2155265570272079981) := rfl
  have hInt35 : (2155265570272079981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2155265570272079981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (132335790234375000 : Int) * 2155265570272079981 = (132335790234375000 : Int) * 2155265570272079981 := rfl
  have hBridge38 : ((q11EdgeS003G030082F04AtanReduced - ((q11EdgeS003G030082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082F04AtanReduced * ((q11EdgeS003G030082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G030082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G030082F04AtanDown_exact : rdn q11EdgeS003G030082F04AtanRatio = q11EdgeS003G030082F04AtanDown := by
  have hBridge1 : q11EdgeS003G030082F04AtanRatio = N3.frac (132335790234375000) (2155265570272079981) := rfl
  have hInt2 : 0 < (2155265570272079981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (67511281273 : Int) * 2155265570272079981 ≤ (132335790234375000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 969802063956504187 rfl
  have hInt4 : (132335790234375000 : Int) * 1099511627776 < ((67511281273 : Int)+1) * 2155265570272079981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1185463506315575793 rfl
  have hBridge5 : (rdn q11EdgeS003G030082F04AtanRatio) = N3.frac (67511281273) 1099511627776 := root129_rdn_cert (67511281273 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082F04AtanDown = N3.frac (67511281273) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67511281273 : Int) * 1099511627776 = (67511281273 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G030082F04AtanRatio) = q11EdgeS003G030082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G030082F04AtanUp_exact : rup q11EdgeS003G030082F04AtanRatio = q11EdgeS003G030082F04AtanUp := by
  have hBridge1 : q11EdgeS003G030082F04AtanRatio = N3.frac (132335790234375000) (2155265570272079981) := rfl
  have hInt2 : 0 < (2155265570272079981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((67511281274 : Int)-1) * 2155265570272079981 < (132335790234375000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 969802063956504186 rfl
  have hInt4 : (132335790234375000 : Int) * 1099511627776 ≤ (67511281274 : Int) * 2155265570272079981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185463506315575794 rfl
  have hBridge5 : (rup q11EdgeS003G030082F04AtanRatio) = N3.frac (67511281274) 1099511627776 := root129_rup_cert (67511281274 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082F04AtanUp = N3.frac (33755640637) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67511281274 : Int) * 549755813888 = (33755640637 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G030082F04AtanRatio) = q11EdgeS003G030082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G030082F04AtanH0 : Rat := ((8936276872007087383336878924618081772078757537219455273740114505116939363653311121937266973133865857585607754548683346024053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G030082F04AtanH1 : Rat := ((2461499359459508777765068438196342360312956268731036874615386122713051685281645690630843408673831803 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G030082F04AtanH2 : Rat := ((1221137364256763650498682417717648593252352136648600790408246820998654955413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G030082F04AtanH3 : Rat := ((144265700075764166733507491390617182940735823717599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G030082F04AtanH4 : Rat := ((13257164057868821837263175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G030082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082F04AtanP1 : Rat := ((4557773099122120500529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G030082F04AtanP2 : Rat := ((20773295623081258865309896355391453489279841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G030082F04AtanP3 : Rat := ((94679967970991050406492278164952373465566861360636936718669535889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G030082F04AtanP4 : Rat := ((431529811043926986991150635999265318318239524968435131138193874436028472592708808985281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G030082F04AtanP5 : Rat := ((1966814964245262165146258475471282638956410994688966388127453783491578358196276567797360186865048968313713649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G030082F04AtanP6 : Rat := ((8964296334987891162387670934328250702377420970216187780807357173755468073123881849030011286990661160162804213587894022910659020321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G030082F04AtanH6_exact : hsum (-q11EdgeS003G030082F04AtanDown ^ 2) 6 0 = q11EdgeS003G030082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G030082F04AtanDown = N3.frac (67511281273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67511281273 : Int) * (67511281273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4557773099122120500529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F04AtanDown ^ 2) = (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) := pow_two q11EdgeS003G030082F04AtanDown
  have hBridge8 : (q11EdgeS003G030082F04AtanDown ^ 2) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F04AtanDown ^ 2)) = N3.frac (-4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G030082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G030082F04AtanH5_exact : hsum (-q11EdgeS003G030082F04AtanDown ^ 2) 5 1 = q11EdgeS003G030082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G030082F04AtanDown = N3.frac (67511281273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67511281273 : Int) * (67511281273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4557773099122120500529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F04AtanDown ^ 2) = (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) := pow_two q11EdgeS003G030082F04AtanDown
  have hBridge8 : (q11EdgeS003G030082F04AtanDown ^ 2) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F04AtanDown ^ 2)) = N3.frac (-4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4557773099122120500529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH6)) = q11EdgeS003G030082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F04AtanDown ^ 2) 5 0 q11EdgeS003G030082F04AtanH6 q11EdgeS003G030082F04AtanH5 q11EdgeS003G030082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_13aaab71958308c0 : q11EdgeS003G030082F04AtanH4 = N3.frac (13257164057868821837263175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F04AtanH4_exact : hsum (-q11EdgeS003G030082F04AtanDown ^ 2) 4 2 = q11EdgeS003G030082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G030082F04AtanDown = N3.frac (67511281273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67511281273 : Int) * (67511281273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4557773099122120500529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F04AtanDown ^ 2) = (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) := pow_two q11EdgeS003G030082F04AtanDown
  have hBridge8 : (q11EdgeS003G030082F04AtanDown ^ 2) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F04AtanDown ^ 2)) = N3.frac (-4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F04AtanH4 = N3.frac (13257164057868821837263175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_13aaab71958308c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4557773099122120500529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4557773099122120500529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH5) = N3.frac (-4557773099122120500529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4557773099122120500529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13257164057868821837263175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH5)) = N3.frac (13257164057868821837263175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13257164057868821837263175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13257164057868821837263175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH5)) = q11EdgeS003G030082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F04AtanDown ^ 2) 4 1 q11EdgeS003G030082F04AtanH5 q11EdgeS003G030082F04AtanH4 q11EdgeS003G030082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8b22a1bac39bf2b9 : q11EdgeS003G030082F04AtanH3 = N3.frac (144265700075764166733507491390617182940735823717599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F04AtanH3_exact : hsum (-q11EdgeS003G030082F04AtanDown ^ 2) 3 3 = q11EdgeS003G030082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G030082F04AtanDown = N3.frac (67511281273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67511281273 : Int) * (67511281273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4557773099122120500529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F04AtanDown ^ 2) = (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) := pow_two q11EdgeS003G030082F04AtanDown
  have hBridge8 : (q11EdgeS003G030082F04AtanDown ^ 2) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F04AtanDown ^ 2)) = N3.frac (-4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F04AtanH3 = N3.frac (144265700075764166733507491390617182940735823717599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8b22a1bac39bf2b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F04AtanH4 = N3.frac (13257164057868821837263175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_13aaab71958308c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4557773099122120500529 : Int) * (13257164057868821837263175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-60423145713603166951043864042119429314499719575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH4) = N3.frac (-60423145713603166951043864042119429314499719575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-60423145713603166951043864042119429314499719575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144265700075764166733507491390617182940735823717599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH4)) = N3.frac (144265700075764166733507491390617182940735823717599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144265700075764166733507491390617182940735823717599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144265700075764166733507491390617182940735823717599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH4)) = q11EdgeS003G030082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F04AtanDown ^ 2) 3 2 q11EdgeS003G030082F04AtanH4 q11EdgeS003G030082F04AtanH3 q11EdgeS003G030082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7d2374e1f6b3aeab : q11EdgeS003G030082F04AtanH2 = N3.frac (1221137364256763650498682417717648593252352136648600790408246820998654955413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F04AtanH2_exact : hsum (-q11EdgeS003G030082F04AtanDown ^ 2) 2 4 = q11EdgeS003G030082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G030082F04AtanDown = N3.frac (67511281273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67511281273 : Int) * (67511281273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4557773099122120500529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F04AtanDown ^ 2) = (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) := pow_two q11EdgeS003G030082F04AtanDown
  have hBridge8 : (q11EdgeS003G030082F04AtanDown ^ 2) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F04AtanDown ^ 2)) = N3.frac (-4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F04AtanH2 = N3.frac (1221137364256763650498682417717648593252352136648600790408246820998654955413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7d2374e1f6b3aeab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F04AtanH3 = N3.frac (144265700075764166733507491390617182940735823717599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8b22a1bac39bf2b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4557773099122120500529 : Int) * (144265700075764166733507491390617182940735823717599 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-657530326931337980508550059438787643218840777240629514005255299426109871 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH3) = N3.frac (-657530326931337980508550059438787643218840777240629514005255299426109871) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-657530326931337980508550059438787643218840777240629514005255299426109871 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221137364256763650498682417717648593252352136648600790408246820998654955413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH3)) = N3.frac (1221137364256763650498682417717648593252352136648600790408246820998654955413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221137364256763650498682417717648593252352136648600790408246820998654955413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221137364256763650498682417717648593252352136648600790408246820998654955413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH3)) = q11EdgeS003G030082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F04AtanDown ^ 2) 2 3 q11EdgeS003G030082F04AtanH3 q11EdgeS003G030082F04AtanH2 q11EdgeS003G030082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cacd32a6534c23e8 : q11EdgeS003G030082F04AtanH1 = N3.frac (2461499359459508777765068438196342360312956268731036874615386122713051685281645690630843408673831803) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F04AtanH1_exact : hsum (-q11EdgeS003G030082F04AtanDown ^ 2) 1 5 = q11EdgeS003G030082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G030082F04AtanDown = N3.frac (67511281273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67511281273 : Int) * (67511281273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4557773099122120500529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F04AtanDown ^ 2) = (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) := pow_two q11EdgeS003G030082F04AtanDown
  have hBridge8 : (q11EdgeS003G030082F04AtanDown ^ 2) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F04AtanDown ^ 2)) = N3.frac (-4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F04AtanH1 = N3.frac (2461499359459508777765068438196342360312956268731036874615386122713051685281645690630843408673831803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cacd32a6534c23e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F04AtanH2 = N3.frac (1221137364256763650498682417717648593252352136648600790408246820998654955413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7d2374e1f6b3aeab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4557773099122120500529 : Int) * (1221137364256763650498682417717648593252352136648600790408246820998654955413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5565667029142367401181632429490332053167454590897074673446934321612097994994144645677801737913477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH2) = N3.frac (-5565667029142367401181632429490332053167454590897074673446934321612097994994144645677801737913477) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5565667029142367401181632429490332053167454590897074673446934321612097994994144645677801737913477 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461499359459508777765068438196342360312956268731036874615386122713051685281645690630843408673831803 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH2)) = N3.frac (2461499359459508777765068438196342360312956268731036874615386122713051685281645690630843408673831803) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461499359459508777765068438196342360312956268731036874615386122713051685281645690630843408673831803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461499359459508777765068438196342360312956268731036874615386122713051685281645690630843408673831803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH2)) = q11EdgeS003G030082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F04AtanDown ^ 2) 1 4 q11EdgeS003G030082F04AtanH2 q11EdgeS003G030082F04AtanH1 q11EdgeS003G030082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3500e4234f94b400 : q11EdgeS003G030082F04AtanH0 = N3.frac (8936276872007087383336878924618081772078757537219455273740114505116939363653311121937266973133865857585607754548683346024053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F04AtanH0_exact : hsum (-q11EdgeS003G030082F04AtanDown ^ 2) 0 6 = q11EdgeS003G030082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G030082F04AtanDown = N3.frac (67511281273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67511281273 : Int) * (67511281273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4557773099122120500529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F04AtanDown ^ 2) = (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) := pow_two q11EdgeS003G030082F04AtanDown
  have hBridge8 : (q11EdgeS003G030082F04AtanDown ^ 2) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F04AtanDown ^ 2)) = N3.frac (-4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F04AtanH0 = N3.frac (8936276872007087383336878924618081772078757537219455273740114505116939363653311121937266973133865857585607754548683346024053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3500e4234f94b400
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F04AtanH1 = N3.frac (2461499359459508777765068438196342360312956268731036874615386122713051685281645690630843408673831803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cacd32a6534c23e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4557773099122120500529 : Int) * (2461499359459508777765068438196342360312956268731036874615386122713051685281645690630843408673831803 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11218955564050879820881006372354372473673034933804198218120165296404646635043617454454175981811728339796736336886718523787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH1) = N3.frac (-11218955564050879820881006372354372473673034933804198218120165296404646635043617454454175981811728339796736336886718523787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11218955564050879820881006372354372473673034933804198218120165296404646635043617454454175981811728339796736336886718523787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936276872007087383336878924618081772078757537219455273740114505116939363653311121937266973133865857585607754548683346024053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH1)) = N3.frac (8936276872007087383336878924618081772078757537219455273740114505116939363653311121937266973133865857585607754548683346024053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936276872007087383336878924618081772078757537219455273740114505116939363653311121937266973133865857585607754548683346024053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936276872007087383336878924618081772078757537219455273740114505116939363653311121937266973133865857585607754548683346024053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082F04AtanDown ^ 2)) * q11EdgeS003G030082F04AtanH1)) = q11EdgeS003G030082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F04AtanDown ^ 2) 0 5 q11EdgeS003G030082F04AtanH1 q11EdgeS003G030082F04AtanH0 q11EdgeS003G030082F04AtanH1_exact hBridge33
theorem q11EdgeS003G030082F04AtanP0_exact : (q11EdgeS003G030082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G030082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G030082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b61e18944d6f6f84 : q11EdgeS003G030082F04AtanP1 = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F04AtanP1_exact : (q11EdgeS003G030082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G030082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G030082F04AtanP1 = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b61e18944d6f6f84
  have hBridge2 : q11EdgeS003G030082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082F04AtanDown = N3.frac (67511281273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67511281273 : Int) * (67511281273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4557773099122120500529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F04AtanDown ^ 2) = (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) := pow_two q11EdgeS003G030082F04AtanDown
  have hBridge10 : (q11EdgeS003G030082F04AtanDown ^ 2) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4557773099122120500529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4557773099122120500529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F04AtanP0 * (q11EdgeS003G030082F04AtanDown ^ 2)) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4557773099122120500529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4557773099122120500529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F04AtanP0 * (q11EdgeS003G030082F04AtanDown ^ 2)) = q11EdgeS003G030082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F04AtanDown ^ 2) 0 q11EdgeS003G030082F04AtanP0 q11EdgeS003G030082F04AtanP1 q11EdgeS003G030082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9b430d29194fa3b2 : q11EdgeS003G030082F04AtanP2 = N3.frac (20773295623081258865309896355391453489279841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F04AtanP2_exact : (q11EdgeS003G030082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G030082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G030082F04AtanP2 = N3.frac (20773295623081258865309896355391453489279841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b430d29194fa3b2
  have hBridge2 : q11EdgeS003G030082F04AtanP1 = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b61e18944d6f6f84
  have hBridge3 : q11EdgeS003G030082F04AtanDown = N3.frac (67511281273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67511281273 : Int) * (67511281273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4557773099122120500529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F04AtanDown ^ 2) = (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) := pow_two q11EdgeS003G030082F04AtanDown
  have hBridge10 : (q11EdgeS003G030082F04AtanDown ^ 2) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4557773099122120500529 : Int) * (4557773099122120500529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20773295623081258865309896355391453489279841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F04AtanP1 * (q11EdgeS003G030082F04AtanDown ^ 2)) = N3.frac (20773295623081258865309896355391453489279841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20773295623081258865309896355391453489279841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20773295623081258865309896355391453489279841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F04AtanP1 * (q11EdgeS003G030082F04AtanDown ^ 2)) = q11EdgeS003G030082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F04AtanDown ^ 2) 1 q11EdgeS003G030082F04AtanP1 q11EdgeS003G030082F04AtanP2 q11EdgeS003G030082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8e92437e662ea8f4 : q11EdgeS003G030082F04AtanP3 = N3.frac (94679967970991050406492278164952373465566861360636936718669535889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F04AtanP3_exact : (q11EdgeS003G030082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G030082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G030082F04AtanP3 = N3.frac (94679967970991050406492278164952373465566861360636936718669535889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8e92437e662ea8f4
  have hBridge2 : q11EdgeS003G030082F04AtanP2 = N3.frac (20773295623081258865309896355391453489279841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b430d29194fa3b2
  have hBridge3 : q11EdgeS003G030082F04AtanDown = N3.frac (67511281273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67511281273 : Int) * (67511281273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4557773099122120500529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F04AtanDown ^ 2) = (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) := pow_two q11EdgeS003G030082F04AtanDown
  have hBridge10 : (q11EdgeS003G030082F04AtanDown ^ 2) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20773295623081258865309896355391453489279841 : Int) * (4557773099122120500529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (94679967970991050406492278164952373465566861360636936718669535889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F04AtanP2 * (q11EdgeS003G030082F04AtanDown ^ 2)) = N3.frac (94679967970991050406492278164952373465566861360636936718669535889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94679967970991050406492278164952373465566861360636936718669535889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (94679967970991050406492278164952373465566861360636936718669535889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F04AtanP2 * (q11EdgeS003G030082F04AtanDown ^ 2)) = q11EdgeS003G030082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F04AtanDown ^ 2) 2 q11EdgeS003G030082F04AtanP2 q11EdgeS003G030082F04AtanP3 q11EdgeS003G030082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8212f87d2d5f5e61 : q11EdgeS003G030082F04AtanP4 = N3.frac (431529811043926986991150635999265318318239524968435131138193874436028472592708808985281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F04AtanP4_exact : (q11EdgeS003G030082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G030082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G030082F04AtanP4 = N3.frac (431529811043926986991150635999265318318239524968435131138193874436028472592708808985281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8212f87d2d5f5e61
  have hBridge2 : q11EdgeS003G030082F04AtanP3 = N3.frac (94679967970991050406492278164952373465566861360636936718669535889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8e92437e662ea8f4
  have hBridge3 : q11EdgeS003G030082F04AtanDown = N3.frac (67511281273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67511281273 : Int) * (67511281273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4557773099122120500529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F04AtanDown ^ 2) = (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) := pow_two q11EdgeS003G030082F04AtanDown
  have hBridge10 : (q11EdgeS003G030082F04AtanDown ^ 2) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94679967970991050406492278164952373465566861360636936718669535889 : Int) * (4557773099122120500529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (431529811043926986991150635999265318318239524968435131138193874436028472592708808985281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F04AtanP3 * (q11EdgeS003G030082F04AtanDown ^ 2)) = N3.frac (431529811043926986991150635999265318318239524968435131138193874436028472592708808985281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (431529811043926986991150635999265318318239524968435131138193874436028472592708808985281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (431529811043926986991150635999265318318239524968435131138193874436028472592708808985281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F04AtanP3 * (q11EdgeS003G030082F04AtanDown ^ 2)) = q11EdgeS003G030082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F04AtanDown ^ 2) 3 q11EdgeS003G030082F04AtanP3 q11EdgeS003G030082F04AtanP4 q11EdgeS003G030082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1bfe975210f4f198 : q11EdgeS003G030082F04AtanP5 = N3.frac (1966814964245262165146258475471282638956410994688966388127453783491578358196276567797360186865048968313713649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F04AtanP5_exact : (q11EdgeS003G030082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G030082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G030082F04AtanP5 = N3.frac (1966814964245262165146258475471282638956410994688966388127453783491578358196276567797360186865048968313713649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1bfe975210f4f198
  have hBridge2 : q11EdgeS003G030082F04AtanP4 = N3.frac (431529811043926986991150635999265318318239524968435131138193874436028472592708808985281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8212f87d2d5f5e61
  have hBridge3 : q11EdgeS003G030082F04AtanDown = N3.frac (67511281273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67511281273 : Int) * (67511281273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4557773099122120500529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F04AtanDown ^ 2) = (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) := pow_two q11EdgeS003G030082F04AtanDown
  have hBridge10 : (q11EdgeS003G030082F04AtanDown ^ 2) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (431529811043926986991150635999265318318239524968435131138193874436028472592708808985281 : Int) * (4557773099122120500529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1966814964245262165146258475471282638956410994688966388127453783491578358196276567797360186865048968313713649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F04AtanP4 * (q11EdgeS003G030082F04AtanDown ^ 2)) = N3.frac (1966814964245262165146258475471282638956410994688966388127453783491578358196276567797360186865048968313713649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1966814964245262165146258475471282638956410994688966388127453783491578358196276567797360186865048968313713649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1966814964245262165146258475471282638956410994688966388127453783491578358196276567797360186865048968313713649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F04AtanP4 * (q11EdgeS003G030082F04AtanDown ^ 2)) = q11EdgeS003G030082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F04AtanDown ^ 2) 4 q11EdgeS003G030082F04AtanP4 q11EdgeS003G030082F04AtanP5 q11EdgeS003G030082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df12ea9db9ead00c : q11EdgeS003G030082F04AtanP6 = N3.frac (8964296334987891162387670934328250702377420970216187780807357173755468073123881849030011286990661160162804213587894022910659020321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G030082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F04AtanP6_exact : (q11EdgeS003G030082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G030082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G030082F04AtanP6 = N3.frac (8964296334987891162387670934328250702377420970216187780807357173755468073123881849030011286990661160162804213587894022910659020321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_df12ea9db9ead00c
  have hBridge2 : q11EdgeS003G030082F04AtanP5 = N3.frac (1966814964245262165146258475471282638956410994688966388127453783491578358196276567797360186865048968313713649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1bfe975210f4f198
  have hBridge3 : q11EdgeS003G030082F04AtanDown = N3.frac (67511281273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67511281273 : Int) * (67511281273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4557773099122120500529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F04AtanDown ^ 2) = (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanDown) := pow_two q11EdgeS003G030082F04AtanDown
  have hBridge10 : (q11EdgeS003G030082F04AtanDown ^ 2) = N3.frac (4557773099122120500529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1966814964245262165146258475471282638956410994688966388127453783491578358196276567797360186865048968313713649 : Int) * (4557773099122120500529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8964296334987891162387670934328250702377420970216187780807357173755468073123881849030011286990661160162804213587894022910659020321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F04AtanP5 * (q11EdgeS003G030082F04AtanDown ^ 2)) = N3.frac (8964296334987891162387670934328250702377420970216187780807357173755468073123881849030011286990661160162804213587894022910659020321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8964296334987891162387670934328250702377420970216187780807357173755468073123881849030011286990661160162804213587894022910659020321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8964296334987891162387670934328250702377420970216187780807357173755468073123881849030011286990661160162804213587894022910659020321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F04AtanP5 * (q11EdgeS003G030082F04AtanDown ^ 2)) = q11EdgeS003G030082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F04AtanDown ^ 2) 5 q11EdgeS003G030082F04AtanP5 q11EdgeS003G030082F04AtanP6 q11EdgeS003G030082F04AtanP5_exact hBridge19
def q11EdgeS003G030082F04AtanSeries : QI := ⟨((9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727 : Rat) / (45045 * 2 ^ 520)), ((9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G030082F04AtanShifted : QI := ⟨((9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727 : Rat) / (45045 * 2 ^ 520)), ((9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G030082F04AtanPositive : QI := ⟨((4451429783768095577802881688823408732969582698259680863398677051200930070156545291130196896721954813145769192586434189258257623125939840410127270590276475772164372099505374307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4451429783770777755502859290976911443946844804841399751326131141236588874069831612761976724845277917339058706157338997675361547923202796629965209405141977358238314145879374749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G030082F04AtanValue : QI := ⟨((1659682194965 : Rat) / 1099511627776), ((1659682194967 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_45d82f71c6af5dfc : q11EdgeS003G030082F04AtanSeries.lo = N3.frac (9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b358a097ba3aca3 : q11EdgeS003G030082F04AtanSeries.hi = N3.frac (9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F04AtanSeries_exact : atser q11EdgeS003G030082F04AtanRatio = q11EdgeS003G030082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G030082F04AtanRatio q11EdgeS003G030082F04AtanDown q11EdgeS003G030082F04AtanUp q11EdgeS003G030082F04AtanH0 q11EdgeS003G030082F04AtanP6 q11EdgeS003G030082F04AtanSeries
    q11EdgeS003G030082F04AtanDown_exact q11EdgeS003G030082F04AtanUp_exact q11EdgeS003G030082F04AtanH0_exact q11EdgeS003G030082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F04AtanDown = N3.frac (67511281273) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G030082F04AtanUp = N3.frac (33755640637) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G030082F04AtanH0 = N3.frac (8936276872007087383336878924618081772078757537219455273740114505116939363653311121937266973133865857585607754548683346024053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3500e4234f94b400
  have hBridge7 : q11EdgeS003G030082F04AtanP6 = N3.frac (8964296334987891162387670934328250702377420970216187780807357173755468073123881849030011286990661160162804213587894022910659020321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_df12ea9db9ead00c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (67511281273 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67511281273 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G030082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (67511281273 : Int) * (8936276872007087383336878924618081772078757537219455273740114505116939363653311121937266973133865857585607754548683346024053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (603299501439475096385945606393837082616523278003591411313312081058176891136484320010886031284133752193313325793986106545240628306459469 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanH0) = N3.frac (603299501439475096385945606393837082616523278003591411313312081058176891136484320010886031284133752193313325793986106545240628306459469) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67511281273 : Int) * (8964296334987891162387670934328250702377420970216187780807357173755468073123881849030011286990661160162804213587894022910659020321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (605191131285890551313064970714801244478261876924593608887871161185179738806437719283484414214391251307987577735961881888437007270685653748633 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanP6) = N3.frac (605191131285890551313064970714801244478261876924593608887871161185179738806437719283484414214391251307987577735961881888437007270685653748633) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (605191131285890551313064970714801244478261876924593608887871161185179738806437719283484414214391251307987577735961881888437007270685653748633 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (605191131285890551313064970714801244478261876924593608887871161185179738806437719283484414214391251307987577735961881888437007270685653748633 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanP6) / (13 : Rat)) = N3.frac (605191131285890551313064970714801244478261876924593608887871161185179738806437719283484414214391251307987577735961881888437007270685653748633) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((603299501439475096385945606393837082616523278003591411313312081058176891136484320010886031284133752193313325793986106545240628306459469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (605191131285890551313064970714801244478261876924593608887871161185179738806437719283484414214391251307987577735961881888437007270685653748633 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanH0) - ((q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanP6) / (13 : Rat))) = N3.frac (9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((603299501439475096385945606393837082616523278003591411313312081058176891136484320010886031284133752193313325793986106545240628306459469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (605191131285890551313064970714801244478261876924593608887871161185179738806437719283484414214391251307987577735961881888437007270685653748633 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9481476475260591695472648162278564697400678876255236569344489402236888863193970571275212500939227098855537554858712837347304065625440257777038262927372302760417 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanH0) + ((q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanP6) / (13 : Rat))) = N3.frac (9481476475260591695472648162278564697400678876255236569344489402236888863193970571275212500939227098855537554858712837347304065625440257777038262927372302760417) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33755640637 : Int) * 1099511627776 - (67511281273 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G030082F04AtanUp - q11EdgeS003G030082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9481476475260591695472648162278564697400678876255236569344489402236888863193970571275212500939227098855537554858712837347304065625440257777038262927372302760417 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanH0) + ((q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G030082F04AtanUp - q11EdgeS003G030082F04AtanDown)) = N3.frac (9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G030082F04AtanSeries.lo = N3.frac (9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45d82f71c6af5dfc
  have hBridge52 : q11EdgeS003G030082F04AtanSeries.hi = N3.frac (9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b358a097ba3aca3
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanH0) - ((q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanP6) / (13 : Rat))) = q11EdgeS003G030082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanH0) + ((q11EdgeS003G030082F04AtanDown * q11EdgeS003G030082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G030082F04AtanUp - q11EdgeS003G030082F04AtanDown)) = q11EdgeS003G030082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b450970b75c384c9 : q11EdgeS003G030082F04AtanShifted.lo = N3.frac (9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8103780540a12747 : q11EdgeS003G030082F04AtanShifted.hi = N3.frac (9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F04AtanShifted_exact : atanS q11EdgeS003G030082F04AtanReduced = q11EdgeS003G030082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G030082F04AtanReduced q11EdgeS003G030082F04AtanRatio q11EdgeS003G030082F04AtanIndex q11EdgeS003G030082F04AtanSeries q11EdgeS003G030082F04AtanShifted
    q11EdgeS003G030082F04AtanIndex_exact q11EdgeS003G030082F04AtanRatio_exact q11EdgeS003G030082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F04AtanSeries.lo = N3.frac (9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45d82f71c6af5dfc
  have hBridge5 : q11EdgeS003G030082F04AtanSeries.hi = N3.frac (9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b358a097ba3aca3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G030082F04AtanSeries.lo) = N3.frac (9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G030082F04AtanSeries.hi) = N3.frac (9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G030082F04AtanShifted.lo = N3.frac (9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b450970b75c384c9
  have hBridge17 : q11EdgeS003G030082F04AtanShifted.hi = N3.frac (9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8103780540a12747
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G030082F04AtanSeries.lo) = q11EdgeS003G030082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G030082F04AtanSeries.hi) = q11EdgeS003G030082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G030082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6d49be677e2dc149 : q11EdgeS003G030082F04AtanPositive.lo = N3.frac (4451429783768095577802881688823408732969582698259680863398677051200930070156545291130196896721954813145769192586434189258257623125939840410127270590276475772164372099505374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f71683af21963337 : q11EdgeS003G030082F04AtanPositive.hi = N3.frac (4451429783770777755502859290976911443946844804841399751326131141236588874069831612761976724845277917339058706157338997675361547923202796629965209405141977358238314145879374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F04AtanPositive_exact : atanP q11EdgeS003G030082F04AtanMagnitude = q11EdgeS003G030082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G030082F04AtanMagnitude q11EdgeS003G030082F04AtanReduced q11EdgeS003G030082F04AtanShifted q11EdgeS003G030082F04AtanPositive
    q11EdgeS003G030082F04AtanReduced_exact q11EdgeS003G030082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F04AtanMagnitude = N3.frac (2155265570272079981) (132335790234375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt7 : (1 : Int) * 132335790234375000 < (2155265570272079981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2022929780037704980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G030082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G030082F04AtanShifted.lo = N3.frac (9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b450970b75c384c9
  have hBridge24 : q11EdgeS003G030082F04AtanShifted.hi = N3.frac (9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8103780540a12747
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9481476475401210858921632032341148744616712052497682172680833027727339588440295441250348843297546287268032550699607241459667826953765711841511803738994143738337 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4451429783768095577802881688823408732969582698259680863398677051200930070156545291130196896721954813145769192586434189258257623125939840410127270590276475772164372099505374307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082F04AtanShifted.hi) = N3.frac (4451429783768095577802881688823408732969582698259680863398677051200930070156545291130196896721954813145769192586434189258257623125939840410127270590276475772164372099505374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9481476475260587501498108351057044097860431822682612334989682314803179270246823557979622572325832464308547049127341272993390355409598770908577877075791824733727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4451429783770777755502859290976911443946844804841399751326131141236588874069831612761976724845277917339058706157338997675361547923202796629965209405141977358238314145879374749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082F04AtanShifted.lo) = N3.frac (4451429783770777755502859290976911443946844804841399751326131141236588874069831612761976724845277917339058706157338997675361547923202796629965209405141977358238314145879374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G030082F04AtanPositive.lo = N3.frac (4451429783768095577802881688823408732969582698259680863398677051200930070156545291130196896721954813145769192586434189258257623125939840410127270590276475772164372099505374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d49be677e2dc149
  have hBridge46 : q11EdgeS003G030082F04AtanPositive.hi = N3.frac (4451429783770777755502859290976911443946844804841399751326131141236588874069831612761976724845277917339058706157338997675361547923202796629965209405141977358238314145879374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f71683af21963337
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4451429783768095577802881688823408732969582698259680863398677051200930070156545291130196896721954813145769192586434189258257623125939840410127270590276475772164372099505374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4451429783768095577802881688823408732969582698259680863398677051200930070156545291130196896721954813145769192586434189258257623125939840410127270590276475772164372099505374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082F04AtanShifted.hi) = q11EdgeS003G030082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4451429783770777755502859290976911443946844804841399751326131141236588874069831612761976724845277917339058706157338997675361547923202796629965209405141977358238314145879374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4451429783770777755502859290976911443946844804841399751326131141236588874069831612761976724845277917339058706157338997675361547923202796629965209405141977358238314145879374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082F04AtanShifted.lo) = q11EdgeS003G030082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G030082F04AtanValue_exact : atanI q11EdgeS003G030082F04AtanArgument = q11EdgeS003G030082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G030082F04AtanArgument q11EdgeS003G030082F04AtanMagnitude q11EdgeS003G030082F04AtanPositive q11EdgeS003G030082F04AtanValue
    q11EdgeS003G030082F04AtanMagnitude_exact q11EdgeS003G030082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F04AtanArgument = N3.frac (2155265570272079981) (132335790234375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt7 : (0 : Int) * 132335790234375000 ≤ (2155265570272079981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2155265570272079981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G030082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082F04AtanPositive.lo = N3.frac (4451429783768095577802881688823408732969582698259680863398677051200930070156545291130196896721954813145769192586434189258257623125939840410127270590276475772164372099505374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d49be677e2dc149
  have hBridge10 : q11EdgeS003G030082F04AtanPositive.hi = N3.frac (4451429783770777755502859290976911443946844804841399751326131141236588874069831612761976724845277917339058706157338997675361547923202796629965209405141977358238314145879374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f71683af21963337
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1659682194965 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4451429783768095577802881688823408732969582698259680863398677051200930070156545291130196896721954813145769192586434189258257623125939840410127270590276475772164372099505374307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1448716065295671412614072480151055643771205886502503616489129769350664798023910033015407444759325039017977202391408008013762810272778101562583921005196621760112748749737951232 rfl
  have hInt13 : (4451429783768095577802881688823408732969582698259680863398677051200930070156545291130196896721954813145769192586434189258257623125939840410127270590276475772164372099505374307 : Int) * 1099511627776 < ((1659682194965 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1500281533357962798080810117720928432460766932777693452356367424167142139157061273478930581417082016159256611339110859958441016149410049039159749500072216639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G030082F04AtanPositive.lo) = N3.frac (1659682194965) 1099511627776 := root129_rdn_cert (1659682194965 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1659682194967 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4451429783770777755502859290976911443946844804841399751326131141236588874069831612761976724845277917339058706157338997675361547923202796629965209405141977358238314145879374749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1448804035528898304458278648917394099007770696381868082259705951075500111756658038437558980535922386217531684496251453638442766630425760214300205910797575865878453218101428223 rfl
  have hInt17 : (4451429783770777755502859290976911443946844804841399751326131141236588874069831612761976724845277917339058706157338997675361547923202796629965209405141977358238314145879374749 : Int) * 1099511627776 ≤ (1659682194967 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1500193563124735906236603948954589977224202122898328986585791242442306825424313268056779045640484668959702129234267414333761059791762390387443464594471262534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G030082F04AtanPositive.hi) = N3.frac (1659682194967) 1099511627776 := root129_rup_cert (1659682194967 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G030082F04AtanValue.lo = N3.frac (1659682194965) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G030082F04AtanValue.hi = N3.frac (1659682194967) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1659682194965 : Int) * 1099511627776 = (1659682194965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G030082F04AtanPositive.lo) = q11EdgeS003G030082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1659682194967 : Int) * 1099511627776 = (1659682194967 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G030082F04AtanPositive.hi) = q11EdgeS003G030082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G030082F04 : EV := ⟨⟨((475136263107 : Rat) / 68719476736), ((7602180210249 : Rat) / 1099511627776)⟩, ⟨((528159460959 : Rat) / 274877906944), ((4225275687829 : Rat) / 2199023255552)⟩, ⟨((1659682194965 : Rat) / 1099511627776), ((1659682194967 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G030082F04AtU_exact : edge q11EdgeS003G030082F04U q11EdgeS003G030082Y = q11EdgeS003G030082F04 := by
  refine q11Edge082_exact q11EdgeS003G030082F04U q11EdgeS003G030082Y q11EdgeS003G030082F04LogArgument q11EdgeS003G030082F04AtanArgument q11EdgeS003G030082F04LogValue q11EdgeS003G030082F04AtanValue q11EdgeS003G030082F04
    q11EdgeS003G030082F04LogArgument_exact q11EdgeS003G030082F04AtanArgument_exact q11EdgeS003G030082F04LogValue_exact q11EdgeS003G030082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F04U = N3.frac (2155265570272079981) (316118710728845000) := rfl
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
  have hInt18 : (0 : Int) * 316118710728845000 ≤ (2155265570272079981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2155265570272079981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G030082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63223742145769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63223742145768 rfl
  have hInt22 : (0 : Int) * 63223742145769 ≤ (26467158046875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26467158046875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G030082F04LogValue.lo = N3.frac (528159460959) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G030082F04LogValue.hi = N3.frac (4225275687829) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (528159460959 : Int) * (274877906944 : Int) = (528159460959 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F04LogValue.lo) = N3.frac (528159460959) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4225275687829 : Int) * (2199023255552 : Int) = (4225275687829 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F04LogValue.hi) = N3.frac (4225275687829) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G030082F04AtanValue.lo = N3.frac (1659682194965) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G030082F04AtanValue.hi = N3.frac (1659682194967) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((528159460959 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (253281554015 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F04LogValue.lo) - (1 : Rat)) = N3.frac (253281554015) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17378809910196142065319936000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2155265570272079981 : Int) * (253281554015 : Int) * (17378809910196142065319936000 : Int) = (109177802590707520790810334743 : Int) * 316118710728845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F04LogValue.lo) - (1 : Rat))) = N3.frac (109177802590707520790810334743) (17378809910196142065319936000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26467158046875 : Int) * (1659682194965 : Int) * (69515239640784568261279744 : Int) = (43927070961723062358984375 : Int) * 63223742145769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G030082Y * q11EdgeS003G030082F04AtanValue.lo) = N3.frac (43927070961723062358984375) (69515239640784568261279744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17378809910196142065319936000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17378809910196142065319936000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((109177802590707520790810334743 : Int) * 69515239640784568261279744 + (43927070961723062358984375 : Int) * 17378809910196142065319936000) * (17378809910196142065319936000 : Int) = (120159570331138286380556428493 : Int) * 17378809910196142065319936000 * 69515239640784568261279744 := rfl
  have hBridge57 : ((q11EdgeS003G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F04AtanValue.lo)) = N3.frac (120159570331138286380556428493) (17378809910196142065319936000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4225275687829 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2026252432277 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F04LogValue.hi) - (1 : Rat)) = N3.frac (2026252432277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (695152396407845682612797440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2155265570272079981 : Int) * (2026252432277 : Int) * (695152396407845682612797440000 : Int) = (4367112103966677526165129946737 : Int) * 316118710728845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F04LogValue.hi) - (1 : Rat))) = N3.frac (4367112103966677526165129946737) (695152396407845682612797440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26467158046875 : Int) * (1659682194967 : Int) * (69515239640784568261279744 : Int) = (43927070961775996675078125 : Int) * 63223742145769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G030082Y * q11EdgeS003G030082F04AtanValue.hi) = N3.frac (43927070961775996675078125) (69515239640784568261279744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (695152396407845682612797440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (695152396407845682612797440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4367112103966677526165129946737 : Int) * 69515239640784568261279744 + (43927070961775996675078125 : Int) * 695152396407845682612797440000) * (695152396407845682612797440000 : Int) = (4806382813584437492915911196737 : Int) * 695152396407845682612797440000 * 69515239640784568261279744 := rfl
  have hBridge77 : ((q11EdgeS003G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F04AtanValue.hi)) = N3.frac (4806382813584437492915911196737) (695152396407845682612797440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17378809910196142065319936000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7602180209712 : Int) * 17378809910196142065319936000 ≤ (120159570331138286380556428493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14721424053594226104958189568 rfl
  have hInt80 : (120159570331138286380556428493 : Int) * 1099511627776 < ((7602180209712 : Int)+1) * 17378809910196142065319936000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2657385856601915960361746431 rfl
  have hBridge81 : (rdn ((q11EdgeS003G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F04AtanValue.lo))) = N3.frac (7602180209712) 1099511627776 := root129_rdn_cert (7602180209712 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (695152396407845682612797440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7602180210249 : Int)-1) * 695152396407845682612797440000 < (4806382813584437492915911196737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 618301655202468219926884646911 rfl
  have hInt84 : (4806382813584437492915911196737 : Int) * 1099511627776 ≤ (7602180210249 : Int) * 695152396407845682612797440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76850741205377462685912793088 rfl
  have hBridge85 : (rup ((q11EdgeS003G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F04AtanValue.hi))) = N3.frac (7602180210249) 1099511627776 := root129_rup_cert (7602180210249 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G030082F04.g.lo = N3.frac (475136263107) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7602180209712 : Int) * 68719476736 = (475136263107 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F04AtanValue.lo))) = q11EdgeS003G030082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G030082F04.g.hi = N3.frac (7602180210249) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7602180210249 : Int) * 1099511627776 = (7602180210249 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F04AtanValue.hi))) = q11EdgeS003G030082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G030082F04.l.lo = N3.frac (528159460959) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (528159460959 : Int) * 274877906944 = (528159460959 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F04LogValue.lo) = q11EdgeS003G030082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G030082F04.l.hi = N3.frac (4225275687829) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4225275687829 : Int) * 2199023255552 = (4225275687829 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F04LogValue.hi) = q11EdgeS003G030082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G030082F04.a.lo = N3.frac (1659682194965) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1659682194965 : Int) * 1099511627776 = (1659682194965 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G030082F04AtanValue.lo = q11EdgeS003G030082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G030082F04.a.hi = N3.frac (1659682194967) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1659682194967 : Int) * 1099511627776 = (1659682194967 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G030082F04AtanValue.hi = q11EdgeS003G030082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G030082F04_exact : edge (q11EdgeS003G030082X + frequencyEdge 4) q11EdgeS003G030082Y = q11EdgeS003G030082F04 := by
  rw [q11EdgeS003G030082F04U_exact]
  exact q11EdgeS003G030082F04AtU_exact

end Li2Lean.P0.Q11Data
end
